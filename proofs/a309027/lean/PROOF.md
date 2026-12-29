# Proof overview

The theorem is the exact Left to Solve root statement for OEIS A309027, expressed directly in Lean 4.34.1.

For a putative proper prime power p^k = 12c² + 4c + 3, let x = 6c + 1. Then x² + 8 = 3p^k. Modulo 8 forces p ≡ 3 and k odd. If p = 3, the difference of two squares rules out a proper power. If 3 divides k, lennyRug's formalized Mordell parity theorem supplies a contradiction.

For prime-degree factors 5 and 7, use Cameron-Lyons's norm descent in the Euclidean ring Z[√−2]. Degree 5 is impossible by the split evaluations at ±3 modulo 11. For degree 7, evaluations at ±94 modulo 491 force their product to vanish. The norm is a power of p, so p = 491. But 491 is −1 modulo 41, and x² + 8 = −3 has no solution there.

For k ≥ 11, the main analytic step is A309027.heightBound in Height.lean. In the cyclic height inequality, take the square shape and parameter 12/5. Let Y = p^k and s² = −8. Use coordinates a² = x + s, c² = −x + s, b² = 2s, and the four ratios ±a/b, ±c/b. The ratio squares sum to one and have product 3Y/32. The finite set includes the ratios and their inverses. Archimedean estimates and p-adic jet estimates give log Y < 100.

This implies Y < 2^145. Put q = k.minFac and y = p^(k/q). When q ≥ 11, y ≥ 11 and y ≡ 3 mod 8, while 3 does not divide y. Thus q < 43. The nine possibilities 11, 13, 17, 19, 23, 29, 31, 37, 41 are eliminated by Sieve.lean. Each mask lists the attainable residues (z² + 8) modulo an auxiliary modulus as a bitset, and each finite statement is checked using ordinary kernel decision procedures.

The final theorem OMA.solution uses no externally asserted conclusion or additional assumption. Its height input is itself a proved theorem of the pinned openai/math library. The audit independently replays its transitive declaration closure in an empty kernel at trust level zero.

Prior credit and pinned original sources are listed in README.md. The scope of this formal proof is exactly the prime-power problem, and it makes no claim concerning the stronger arbitrary-base paper theorem.

