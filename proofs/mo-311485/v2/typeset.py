"""Add running heads and folios to the PDF produced from paper.tex.

Usage: python typeset.py /path/to/raw/paper.pdf /path/to/finished/paper.pdf
The input must be the output of two pdfLaTeX passes.
"""
from io import BytesIO
from pathlib import Path
import argparse
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

def render(src: Path, dst: Path):
    if src.resolve() == dst.resolve():
        raise SystemExit("Use a separate output path.")
    pdf = PdfWriter(clone_from=src)
    count = len(pdf.pages)
    if count != 9:
        raise SystemExit("Unexpected page count. Check the TeX log and fonts.")
    ink, dark, light = map(HexColor, ("#006F6C", "#36516A", "#B3CACD"))
    for k, page in enumerate(pdf.pages, 1):
        w, h = float(page.mediabox.width), float(page.mediabox.height)
        x = 28 * 72 / 25.4
        buf = BytesIO()
        c = Canvas(buf, pagesize=(w, h), invariant=1)
        c.setLineWidth(0.5)
        c.setStrokeColor(light)
        c.line(x, h-55, w-x, h-55)
        c.line(x, 54, w-x, 54)
        c.setStrokeColor(ink)
        c.setLineWidth(1.7)
        c.line(x, h-55, x+50, h-55)
        c.setFillColor(ink)
        c.setFont("Helvetica-Bold", 8.3)
        c.drawString(x, h-43, "MO 311485    /    NUMBER THEORY")
        c.setFillColor(dark)
        c.setFont("Helvetica", 8.3)
        c.drawRightString(w-x, h-43, "RESEARCH NOTE    /    V2")
        c.drawString(x, 37, "Reciprocal polynomial sums")
        c.setFont("Helvetica-Bold", 8.3)
        c.setFillColor(ink)
        c.drawRightString(w-x, 37, f"{k:02d}    /    {count:02d}")
        c.showPage()
        c.save()
        page.merge_page(PdfReader(buf).pages[0])
    pdf.add_metadata({"/Title":"Transcendence of reciprocal polynomial sums",
                      "/Subject":"Reflection, square classes and signed squarefree radicands",
                      "/Author":"xiaopengu114-lang with OpenAI Codex"})
    with dst.open("wb") as out:
        pdf.write(out)

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    render(args.source, args.output)
