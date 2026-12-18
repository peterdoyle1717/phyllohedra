# Phyllohedra

A sweepout moves a loop across a sphere once, starting and ending with the loop collapsed to a point. The **sweepgirth** is the infimum, over all sweepouts, of the maximum loop length. We formalize a model for triangulated spheres with a hexagonal norm on each triangle. The six unit edge vectors are the vertices of its unit ball.

We prove in Lean that **discrete sweepgirth**, obtained using edge loops, equals continuous sweepgirth in this model. On a **6-net**, where every vertex has degree at most six, an optimal edge-loop sweepout can be drawn so the swept region only grows, and the sweepgirth equals the length of a shortest balanced closed walk.

At sweepgirths 3, 4, 5, and 6, every 6-net with at least 9, 15, 24, and 35 vertices, respectively, has a capped tube. A **phyllohedron** is a 6-net with a capped tube whose area, measured in pairs of unit triangles, exceeds half the square of its circumference in the hexagonal metric. The sharp thresholds for being a phyllohedron at those sweepgirths are 11, 23, 34, and 53 vertices. If the tube is cut open and laid flat, its **eisengirth** $(a,b)$ gives the shift that rejoins the cut, in $a$ steps along one Eisenstein lattice direction and $b$ along another $60^\circ$ away, with $a\ge b\ge 0$. A phyllohedron has a unique eisengirth and sweepgirth $a+b$.

Build with `lake build`. The Lean entry point is `import Chambers`.

## Background

The sweepout results of Chambers and Liokumovich [1] and Chambers, Chambers, de Mesmay, Ophelders, and Rotman [2] show that on Riemannian spheres, sweepouts can be made simple and monotone while preserving a strict length bound. Chambers, de Mesmay, and Ophelders [3] proved a monotonicity theorem for annuli using a different notion of discrete homotopy. Their moves cross one face at a time or add or remove an edge backtrack. Our moves can advance a whole loop in one step.

Došlić [4] proved that fullerenes are cyclically 5-edge-connected. Kardoš and Škrekovski [5] classified short cyclic cuts and nanotube caps. Kardoš, Krnc, Lužar, and Škrekovski [6] extended the cut classification to size seven.

Thanks to the Lean and Mathlib contributors, to Claude, GPT, DeepSeek, and GLM for contributions to the research, and to Anthropic and OpenAI for supporting the research program.

## References

1. Gregory R. Chambers and Yevgeny Liokumovich. *Optimal sweepouts of a Riemannian 2-sphere*. J. Eur. Math. Soc. 21 (2019), 1361–1377. DOI [10.4171/JEMS/863](https://doi.org/10.4171/JEMS/863)
2. Erin Wolf Chambers, Gregory R. Chambers, Arnaud de Mesmay, Tim Ophelders, and Regina Rotman. *Constructing monotone homotopies and sweepouts*. J. Differential Geom. 119 (2021), 383–401. DOI [10.4310/JDG/1635368350](https://doi.org/10.4310/JDG/1635368350)
3. Erin Wolf Chambers, Arnaud de Mesmay, and Tim Ophelders. *On the complexity of optimal homotopies*. Proc. SODA (2018), 1121–1134. DOI [10.1137/1.9781611975031.73](https://doi.org/10.1137/1.9781611975031.73)
4. Tomislav Došlić. *Cyclical edge-connectivity of fullerene graphs and (k, 6)-cages*. J. Math. Chem. 33 (2003), 103–112. DOI [10.1023/A:1023299815308](https://doi.org/10.1023/A:1023299815308)
5. František Kardoš and Riste Škrekovski. *Cyclic edge-cuts in fullerene graphs*. J. Math. Chem. 44 (2008), 121–132. DOI [10.1007/s10910-007-9296-9](https://doi.org/10.1007/s10910-007-9296-9)
6. František Kardoš, Matjaž Krnc, Borut Lužar, and Riste Škrekovski. *Cyclic 7-edge-cuts in fullerene graphs*. J. Math. Chem. 47 (2010), 771–789. DOI [10.1007/s10910-009-9599-0](https://doi.org/10.1007/s10910-009-9599-0)
