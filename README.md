# Teorema #490 de MILO — Certificación de normas módulo 625 para las 144 ecuaciones de la familia L = 5^a · 17 · 3761

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador formal / Formal identifier:** `MILO.Codigo05.Bloque5.normas_mod625_familia_3761`  
**Fuente en MILO / MILO source:** `FORMAL_N3/Codigo05_Familias_3761_7853_10133_Bloque5_EnlaceGeometrico_Ensamblaje.lean` (Código #5, Bloque 5, L34–L184)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar o `0` axiomas) + Python/SymPy exacto.

---

## Resumen en Español

En el problema del cuadrado mágico $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, distintos y primitivos, con las ocho sumas mágicas iguales), los niveles $N_1$ ($\omega(E) = 1$) y $N_2$ ($\omega(E) = 2$) están cerrados en MILO. En el nivel $N_3$ ($\omega(E) = 3$), el Código #5 estudia la familia infinita de centros $L = 5^a \cdot 17 \cdot 3\,761$ ($a \ge 1$). El enlace geométrico-algebraico del soporte doble $\{5\}/\{17, 3\,761\}$ reduce la existencia de soluciones a $144$ ecuaciones lineales homogéneas $A X + B Y = 0$ sobre un entero gaussiano primitivo $(X, Y)$ de norma $X^2 + Y^2 = 5^{4a}$.

### Enunciado del Teorema #490

Mediante el algoritmo de Euclides extendido estructural (`egcdInt`, sin `Int.gcd` ni `native_decide`):
$$(\mathrm{eqsList}\;40\;49\;3761).\mathrm{length} = 144 \;\land\; (\mathrm{eqsList}\;40\;49\;3761).\mathrm{all}\;\mathrm{rowBezoutMod625} = \mathrm{true},$$
certificando que las $144/144$ ecuaciones admiten un factor común $g > 0$, identidad de Bézout $u m + v n = 1$ para $(u, v) = (A/g, B/g)$ y norma primitiva $(u^2 + v^2) \bmod 625 \neq 0$.

### Nota de auditoría aritmética exacta y cuatro motores certificados

Al auditar en SymPy la descomposición gaussiana de $r = 3\,761$, se detectó que el comentario original citaba $40^2 + 49^2$ (que vale $4\,001$), mientras la descomposición exacta es **$25^2 + 56^2 = 3\,761$**. Por rigor científico, este paquete preserva intacto el Teorema #490 (`eqsList 40 49 3761`, `144/144`) y certifica además en Lean 4 la descomposición exacta `eqsList 25 56 3761` (`144/144`):

1. **Motor 1 (`motor1_auditoria_gaussiana_y_cierre_exacto_25_56_3761_490`):** certifica $1^2 + 4^2 = 17$, $(1+4i)^4 = (161, -240)$, $40^2 + 49^2 = 4\,001$, $25^2 + 56^2 = 3\,761$, $(25+56i)^4 = (-1\,534\,879, -14\,061\,600)$, y el cierre completo **`144/144`** de `eqsList 25 56 3761`.
2. **Motor 2 (`motor2_puente_universal_exclusion_mod625_490`):** demuestra el puente universal de exclusión para todo $a \ge 1$, todo par primitivo $(X, Y)$ con $X^2 + Y^2 = 5^{4a}$ y toda fila que pase `rowBezoutMod625`.
3. **Motor 3 (`motor3_estructura_144_y_normas_coList_490`):** certifica $144 = 6 \cdot 24$ y que las cinco entradas de `coList 25 56 3761` tienen norma idéntica $(17 \cdot 3\,761)^4$.
4. **Motor 4 (`motor4_necesidad_hipotesis_y_testigos_mod625_490`):** certifica testigos de necesidad para $a \ge 1$, $\gcd(X, Y) = 1$, y no trivialidad del filtro (`rowBezoutMod625 (7, 24) = false` con $7^2 + 24^2 = 625$).

### Delimitación honesta del alcance

El Teorema #490 y sus motores cierran incondicionalmente el enlace lineal-norma módulo $625$ del soporte doble $\{5\}/\{17, 3\,761\}$ para todo $a \ge 1$ (tanto en los parámetros originales `(40, 49)` como en la descomposición exacta `(25, 56)` de $3\,761$). No cierran por sí solos las demás ramas de la familia $5^a \cdot 17 \cdot 3\,761$, el cierre global de $N_3$ ni el problema general $9/9$ con $\omega(E) \ge 4$.

---

## English Summary

In the strictly positive $3\times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, nine distinct primitive squares with all eight magic sums equal), levels $N_1$ ($\omega(E) = 1$) and $N_2$ ($\omega(E) = 2$) are closed in MILO. At level $N_3$ ($\omega(E) = 3$, Code #5, infinite family $L = 5^a \cdot 17 \cdot 3\,761$, $a \ge 1$), **Theorem #490** (`normas_mod625_familia_3761`) certifies via structural extended Euclid (`egcdInt`, without `Int.gcd` or `native_decide`) that all $144/144$ homogeneous linear equations in `eqsList 40 49 3761` have primitive reduction $(u, v)$ with Bézout identity $um + vn = 1$ and $(u^2 + v^2) \bmod 625 \neq 0$.

Our exact SymPy audit also flagged that $40^2 + 49^2 = 4\,001$ whereas the true Gaussian splitting is $25^2 + 56^2 = 3\,761$. The verified package therefore preserves Theorem #490 verbatim and additionally certifies all $144/144$ equations for `eqsList 25 56 3761` in Lean 4.36.0 + Mathlib, together with the universal exclusion bridge for all $a \ge 1$, norm uniformity $(17\cdot 3\,761)^4$, and sharp necessity witnesses.

---

## Contenido del paquete (12 archivos canónicos)

| Archivo | Descripción |
|---|---|
| `Articulo_Cientifico_Teorema_490.pdf` / `.tex` | Artículo científico autocontenido (A4, márgenes 2.5 cm, `ALL_OK=True`). |
| `Demostracion_Completa_Teorema_490.pdf` / `.tex` | Demostración completa paso a paso (A4, márgenes 2.5 cm, `ALL_OK=True`). |
| `Teorema490NormasMod625.lean` | Extracto puro del Teorema #490 (`0 sorry`, núcleo de Lean 4). |
| `Teorema490NormasMod625Verificado.lean` | Módulo Lake con los 4 motores estructurales y Teorema Maestro. |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen de certificación formal Lean 4 + Python/SymPy + MiKTeX. |
| `verificacion_lean_registro.txt` | Registro íntegro de compilación serial en Lean 4.36.0. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake para Lean 4.36.0 + Mathlib. |
| `README.md` | Documentación científica bilingüe (Español / English). |
