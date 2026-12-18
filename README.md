# Phyllohedra

This archive proves in Lean that, on any triangulated sphere, **discrete sweepgirth** defined using edge loops equals the Chambers–Liokumovich sweepgirth for the hexagonal Finsler metric. On a **6-net**, where every vertex has degree at most six, it also equals the length of a shortest balanced closed walk. An edge-loop sweepout attains this length without retreat. [Edge-loop theorem](Chambers/Hex/EdgeLoop.lean) · [6-net theorem](Chambers/SixNetPackage.lean)

The archive also shows when small sweepgirth forces a tube. For sweepgirth 3, 4, 5, and 6, a 6-net has a capped tube from 9, 15, 24, and 35 vertices, respectively. The sharp thresholds for being a **phyllohedron**, which requires a longer tube, are 11, 23, 34, and 53. Every phyllohedron has a unique **eisengirth** $(a,b)$ and sweepgirth $a+b$. [Tube theorem](Chambers/Tube/Grown.lean) · [Size theorem](Chambers/Tube/Size.lean) · [Eisengirth](Chambers/Tube/Short.lean)

Build with `lake build`. The Lean entry point is `import Chambers`.

## Prior work and acknowledgments

Gregory R. Chambers and Yevgeny Liokumovich showed that sweepouts of a Riemannian sphere can be made simple while preserving a strict length bound. Erin Wolf Chambers, Gregory R. Chambers, Arnaud de Mesmay, Tim Ophelders, and Regina Rotman proved the corresponding monotone sweepout theorem. [*Optimal sweepouts of a Riemannian 2-sphere*](https://arxiv.org/abs/1411.6349) · [*Constructing monotone homotopies and sweepouts*](https://arxiv.org/abs/1704.06175)

Erin Wolf Chambers, Arnaud de Mesmay, and Tim Ophelders proved a monotonicity theorem for annuli using a different notion of discrete homotopy. Their moves cross one face at a time or add or remove an edge backtrack. Our moves can advance a whole loop in one step. [*On the complexity of optimal homotopies*](https://arxiv.org/abs/1711.00788)

For fullerenes, Tomislav Došlić established their cyclic edge-connectivity. František Kardoš and Riste Škrekovski classified short cyclic cuts and nanotube caps. František Kardoš, Matjaž Krnc, Borut Lužar, and Riste Škrekovski extended the classification to cuts of size seven. [Došlić](https://doi.org/10.1023/A:1023299815308) · [Kardoš and Škrekovski](https://users.fmf.uni-lj.si/skreko/Old/MyPapers/01031.pdf) · [Kardoš, Krnc, Lužar, and Škrekovski](https://users.fmf.uni-lj.si/skreko/Old/MyPapers/01083.pdf)

Thanks to the Lean and Mathlib contributors, to Claude, GPT, DeepSeek, and GLM for contributions to the research, and to Anthropic and OpenAI for supporting the research program.
