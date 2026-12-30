import Teorema490NormasMod625
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace MILO.Teorema490Verificado

open MILO.Codigo05.Bloque5

/-!
# Teorema #490 de MILO — Verificación ampliada con cuatro motores estructurales y Teorema Maestro

Construcción certificada sobre `Teorema490NormasMod625`:
- **Motor 1 (`motor1_auditoria_gaussiana_y_cierre_exacto_25_56_3761_490`):** auditoría aritmética
  exacta de las descomposiciones gaussianas (`1² + 4² = 17`, `40² + 49² = 4001 ≠ 3761`,
  `25² + 56² = 3761`), sus cuartas potencias `(1+4i)⁴ = (161, -240)` y
  `(25+56i)⁴ = (-1534879, -14061600)`, y certificación formal de que las `144/144` ecuaciones de
  la descomposición exacta `eqsList 25 56 3761` también pasan `rowBezoutMod625`.
- **Motor 2 (`motor2_puente_universal_exclusion_mod625_490`):** puente algebraico-geométrico
  universal (`primitive_norm_bezout` + divisibilidad por `625 = 5⁴`) que demuestra la exclusión
  para todo `a ≥ 1`, todo par primitivo `(X, Y)` con `X² + Y² = 5^(4a)` y toda fila que pase
  `rowBezoutMod625` (aplicable tanto a `eqsList 40 49 3761` como a `eqsList 25 56 3761`).
- **Motor 3 (`motor3_estructura_144_y_normas_coList_490`):** estructura combinatoria `144 = 6 · 24`
  y verificación exacta de que las 5 entradas de `coList 25 56 3761` tienen norma `(17 · 3761)⁴`.
- **Motor 4 (`motor4_necesidad_hipotesis_y_testigos_mod625_490`):** testigos exactos probando la
  necesidad de `a ≥ 1`, de la coprimalidad `gcd(X, Y) = 1`, y la no trivialidad del filtro
  `rowBezoutMod625 (7, 24) = false` (`7² + 24² = 625`).
-/

private theorem p3761_exact_0 : (eqsPair 25 56 3761 0 1).all rowBezoutMod625 = true := by decide
private theorem p3761_exact_1 : (eqsPair 25 56 3761 0 2).all rowBezoutMod625 = true := by decide
private theorem p3761_exact_2 : (eqsPair 25 56 3761 0 3).all rowBezoutMod625 = true := by decide
private theorem p3761_exact_3 : (eqsPair 25 56 3761 1 2).all rowBezoutMod625 = true := by decide
private theorem p3761_exact_4 : (eqsPair 25 56 3761 1 3).all rowBezoutMod625 = true := by decide
private theorem p3761_exact_5 : (eqsPair 25 56 3761 2 3).all rowBezoutMod625 = true := by decide

/-- **Motor 1**: Auditoría gaussiana exacta (`25² + 56² = 3761` frente a `40² + 49² = 4001`) y
    certificación formal de las `144/144` ecuaciones de `eqsList 25 56 3761`. -/
theorem motor1_auditoria_gaussiana_y_cierre_exacto_25_56_3761_490 :
    ((1 : Int) ^ 2 + 4 ^ 2 = 17 ∧ gpow4 (1, 4) = (161, -240)) ∧
    ((40 : Int) ^ 2 + 49 ^ 2 = 4001 ∧ (25 : Int) ^ 2 + 56 ^ 2 = 3761 ∧
     gpow4 (25, 56) = (-1534879, -14061600)) ∧
    ((eqsList 25 56 3761).length = 144 ∧ (eqsList 25 56 3761).all rowBezoutMod625 = true) :=
  ⟨by decide, by decide,
   ⟨len_eqsList 25 56 3761,
    all_eqsList_of_pairs 25 56 3761
      p3761_exact_0 p3761_exact_1 p3761_exact_2 p3761_exact_3 p3761_exact_4 p3761_exact_5⟩⟩

private theorem primitive_norm_bezout_490 (u v m n X Y A B : Int)
    (hbez : u * m + v * n = 1) (hbezXY : X * A + Y * B = 1)
    (hlin : u * X + v * Y = 0) : X ^ 2 + Y ^ 2 = u ^ 2 + v ^ 2 := by
  let t := m * Y - n * X
  have hx : X = -v * t := by
    dsimp [t]
    have h1 : X * (u * m + v * n) - m * (u * X + v * Y) = -v * (m * Y - n * X) := by ring
    rw [hbez, hlin] at h1; linarith
  have hy : Y = u * t := by
    dsimp [t]
    have h1 : Y * (u * m + v * n) - n * (u * X + v * Y) = u * (m * Y - n * X) := by ring
    rw [hbez, hlin] at h1; linarith
  let w := -v * A + u * B
  have htw : t * w = 1 := by
    dsimp [w]
    have h1 : t * (-v * A + u * B) = (-v * t) * A + (u * t) * B := by ring
    rw [← hx, ← hy] at h1
    linarith
  have htw2 : (t * t) * (w * w) = 1 := by
    calc (t * t) * (w * w) = (t * w) * (t * w) := by ring
      _ = 1 := by rw [htw]; norm_num
  have ht : t * t = 1 := Int.eq_one_of_mul_eq_one_right (mul_self_nonneg t) htw2
  calc X ^ 2 + Y ^ 2 = (-v * t) ^ 2 + (u * t) ^ 2 := by rw [hx, hy]
    _ = (u ^ 2 + v ^ 2) * (t * t) := by ring
    _ = u ^ 2 + v ^ 2 := by rw [ht, mul_one]

private theorem pow5_dvd625_490 (a : Nat) (ha : 1 ≤ a) : (625 : Int) ∣ (5 : Int) ^ (4 * a) := by
  refine ⟨(5 : Int) ^ (4 * (a - 1)), ?_⟩
  have he : 4 * a = 4 + 4 * (a - 1) := by omega
  rw [he, pow_add]
  have h54 : (5 : Int) ^ 4 = 625 := by decide
  rw [h54]

/-- **Motor 2**: Puente universal de exclusión módulo `625` para todo `a ≥ 1` y toda fila que pase
    `rowBezoutMod625` (en particular todas las 144 filas de `eqsList 40 49 3761` y `eqsList 25 56 3761`). -/
theorem motor2_puente_universal_exclusion_mod625_490
    (a : Nat) (ha : 1 ≤ a) (X Y A B : Int)
    (hbezXY : X * A + Y * B = 1) (hpow : X ^ 2 + Y ^ 2 = (5 : Int) ^ (4 * a))
    (ab : GZ) (hok : rowBezoutMod625 ab = true)
    (hlin : ab.1 * X + ab.2 * Y = 0) : False := by
  unfold rowBezoutMod625 at hok
  set res := egcdInt ab.1 ab.2
  rcases res with ⟨g, m, n⟩
  dsimp only at hok
  split at hok
  · exact Bool.noConfusion hok
  · rename_i hgn
    have hg : g ≠ 0 := by omega
    set u := ab.1 / g
    set v := ab.2 / g
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
    rcases hok with ⟨⟨⟨ha1, hb1⟩, hbez⟩, hmod⟩
    have hp : g * (u * X + v * Y) = 0 := by
      have h1 : g * (u * X + v * Y) = (g * u) * X + (g * v) * Y := by ring
      rw [← ha1, ← hb1] at h1
      linarith
    have huvlin : u * X + v * Y = 0 := (mul_eq_zero.mp hp).resolve_left hg
    have hnorm := primitive_norm_bezout_490 u v m n X Y A B hbez hbezXY huvlin
    have hn : u * u + v * v = (5 : Int) ^ (4 * a) := by
      have : u * u + v * v = u ^ 2 + v ^ 2 := by ring
      rw [this, ← hnorm, hpow]
    rw [hn] at hmod
    exact hmod (Int.emod_eq_zero_of_dvd (pow5_dvd625_490 a ha))

/-- **Motor 3**: Descomposición combinatoria `144 = 6 · 24` y norma uniforme `(17 · 3761)⁴`
    de las 5 coordenadas de `coList 25 56 3761`. -/
theorem motor3_estructura_144_y_normas_coList_490 :
    pairs4.length = 6 ∧
    (coList 25 56 3761).all (fun c => decide (c.1 ^ 2 + c.2 ^ 2 = ((17 * 3761 : Int) ^ 4))) = true := by
  decide

/-- **Motor 4**: Testigos exactos de necesidad de `a ≥ 1`, coprimalidad `gcd(X, Y) = 1` y no
    trivialidad del filtro (`rowBezoutMod625 (7, 24) = false` con `7² + 24² = 625`). -/
theorem motor4_necesidad_hipotesis_y_testigos_mod625_490 :
    (rowBezoutMod625 (1, 0) = true ∧ (1 : Int) * 0 + 0 * 1 = 0 ∧ (0 : Int) ^ 2 + 1 ^ 2 = 5 ^ (4 * 0)) ∧
    ((1 : Int) * 0 + 0 * 25 = 0 ∧ (0 : Int) ^ 2 + 25 ^ 2 = 5 ^ (4 * 1)) ∧
    ((7 : Int) ^ 2 + 24 ^ 2 = 625 ∧ rowBezoutMod625 (7, 24) = false) := by
  decide

/-- **Teorema Maestro #490**: Conjunción certificada del Teorema #490 (`normas_mod625_familia_3761`),
    la versión exacta `25² + 56² = 3761` y la exclusión universal para todo `a ≥ 1`. -/
theorem teorema_maestro_490 :
    ((eqsList 40 49 3761).length = 144 ∧ (eqsList 40 49 3761).all rowBezoutMod625 = true) ∧
    ((eqsList 25 56 3761).length = 144 ∧ (eqsList 25 56 3761).all rowBezoutMod625 = true) ∧
    (∀ (a : Nat) (X Y A B : Int) (ab : GZ),
      1 ≤ a → X * A + Y * B = 1 → X ^ 2 + Y ^ 2 = (5 : Int) ^ (4 * a) →
      (ab ∈ eqsList 40 49 3761 ∨ ab ∈ eqsList 25 56 3761) →
      ab.1 * X + ab.2 * Y = 0 → False) := by
  refine ⟨normas_mod625_familia_3761, motor1_auditoria_gaussiana_y_cierre_exacto_25_56_3761_490.2.2, ?_⟩
  intro a X Y A B ab ha hbez hpow hmem hlin
  have hok : rowBezoutMod625 ab = true := by
    rcases hmem with h1 | h2
    · exact List.all_eq_true.mp normas_mod625_familia_3761.2 ab h1
    · exact List.all_eq_true.mp motor1_auditoria_gaussiana_y_cierre_exacto_25_56_3761_490.2.2.2 ab h2
  exact motor2_puente_universal_exclusion_mod625_490 a ha X Y A B hbez hpow ab hok hlin

#print axioms motor1_auditoria_gaussiana_y_cierre_exacto_25_56_3761_490
#print axioms motor2_puente_universal_exclusion_mod625_490
#print axioms motor3_estructura_144_y_normas_coList_490
#print axioms motor4_necesidad_hipotesis_y_testigos_mod625_490
#print axioms teorema_maestro_490

end MILO.Teorema490Verificado
