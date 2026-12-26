# Reproduction guide · 复算说明

Use a fresh extraction of the release archive, or a checkout that preserves the supplied bytes. Work in the directory containing this file. Keep Python assertions on. In particular, omit `-O` and leave PYTHONOPTIMIZE unset. The main checks use Python 3.10+ with only its standard library. They run offline.

## Full verification

    python -B -X utf8 verify.py --hashes-only
    python -B -X utf8 verify.py --workers 4

The second command checks the same [manifest](SHA256SUMS.txt) and runs both verifiers as separate processes. A complete run ends with `Both exact finite verifications passed.` The worker count is optional and defaults to one. Parallelism applies to the second check. A recorded four-worker run of this check took about 17 minutes. Times vary. A checksum mismatch should be investigated before running or interpreting the checks. For an independent integrity check, compare the release asset hashes against the published values.

The two proof programs can also be run directly.

    python -B -X utf8 -u certificate/verify_low_exact.py
    python -B -X utf8 -u certificate/verify_rational.py --workers 4

* **Sections 2–3** of the [paper](MO236296-en.pdf) reduce the smaller-variance case to the [first program](certificate/verify_low_exact.py). It constructs its own profiles and subdivisions. With $s=\sigma^2/\alpha^2$, the upper bound on the coefficient of $s$ in $\mathbb E|Z_n|/\alpha\le1+c s$ rounds up to $9899959/10^7$ on the seven bands. The deterministic endpoint is also covered analytically. See the [low log](review/standard-low.log).
* **Sections 4–7** use $m=1/(1+s)$. The [second program](certificate/verify_rational.py) reads five JSON files and five NPZ files in [certificate/](certificate/), indexed from 0 to 4. Its own reader decodes the integer arrays. It recomputes the estimates, covers the parameter domains and checks the quadratic corrections on full triangles. The upper bound on $\mathbb E|Z_n|/(\alpha(1+s))$ rounds up to $998921154/10^9$. Thus the proposed estimate follows from $0.999(1+s)\le1+0.999s$. See the [high log](review/standard-high.log).
* These two numbers have different normalizations. A run restricted to selected bands cannot establish the joint conclusion. The proof does not require reproducing a numerical search for auxiliary functions. Reviewers should check the functions and their mathematical use directly.

## Additional checks

    python -B -X utf8 audit/crosscheck.py certificate

The [analytical audit](audit/ANALYTIC-AUDIT.md) explains which computations this diagnostic repeats or samples. Four more Python diagnostics and all rerun logs are documented in the [computational review](review/README.md). Some inputs and routines are shared. For the optional accelerated implementation and its additional audit, install NumPy and provide a compatible C compiler with signed 128-bit integers. For example, the reviewers ran

    python -B -X utf8 -u certificate/verify_high.py --trap --cc clang
    python -B -X utf8 -u certificate/audit_exact.py --workers 6 --cc clang

The compiled implementation rounds more conservatively. Its bound of $0.998935888$ also suffices. No compiled code is needed by the primary pair of checks. The trusted components for that route include the mathematical reduction, the two verifier programs, Python and the execution environment. The checksums protect against accidental changes if the reference hashes are authentic. Finite verification alone cannot certify the analytical reduction.

Both TeX sources are standalone. Use Tectonic or a XeLaTeX installation with the packages and fonts specified in the preambles, for example by running the following commands from a working copy. Rendering is optional. PDF bytes may differ across environments and builds.

    tectonic MO236296-en.tex
    tectonic MO236296-zh.tex

## 中文复算说明

解压后进入含本说明的目录，用 Python 3.10 或更新版本。开启断言，勿加优化选项，清除 PYTHONOPTIMIZE 环境变量。第一条命令只比对文件摘要。第二条命令先比对摘要，再完整执行两项标准库验证。无需联网或安装求解器。

    python -B -X utf8 verify.py --hashes-only
    python -B -X utf8 verify.py --workers 4

[中文稿](MO236296-zh.pdf)第 2 至 3 节的小方差计算从头枚举矩约束顶点，覆盖七段。上取整所得 $0.9899959$ 是 $1+c s$ 中的系数上界。第 4 至 7 节的大方差计算读取五组 JSON 和 NPZ 数据，核验从单步误差、尾项到整片三角形的估计。所得 $0.998921154$ 是用 $\alpha(1+s)$ 归一化后的上界。因为 $0.999(1+s)\le1+0.999s$，两部分在 $s=3/2$ 接合并给出母题所需的界。

核验时请保留证书原始字节和换行。对照[解析复核摘要](audit/ANALYTIC-AUDIT.zh.md)检查从一般分布到有限算术的每一步，再按[程序复核说明](review/README.md)查阅各项日志和附加检测。任选单段、查看日志或只核对摘要都不能替代全量复算。附加的 C 版本和排版工具不会参与两项标准库核验。论文、脚本及数据共同供外部审阅，目前尚无人类同行评审、Lean 证明或平台验收。
