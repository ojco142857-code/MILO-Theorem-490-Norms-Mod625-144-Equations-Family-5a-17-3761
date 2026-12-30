namespace MILO.Codigo05.Bloque5

/-!
# Teorema #490 de MILO (`normas_mod625_familia_3761`)

Extracto autocontenido de `FORMAL_N3/Codigo05_Familias_3761_7853_10133_Bloque5_EnlaceGeometrico_Ensamblaje.lean`
(Código #5, Bloque 5, líneas 34–184).

Certifica mediante el algoritmo de Euclides extendido estructural (sin `Int.gcd` ni `native_decide`)
que las `144/144` ecuaciones lineales de `eqsList 40 49 3761` poseen factor común `g > 0`,
identidad de Bézout `u * m + v * n = 1` y `(u^2 + v^2) % 625 ≠ 0`.
-/

abbrev GZ := Int × Int

def gmul (z w : GZ) : GZ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gpow4 (z : GZ) : GZ :=
  let z2 := gmul z z
  gmul z2 z2

def egcdTail : Nat → Nat → Nat → Int → Int → Int → Int → Nat × Int × Int
  | 0, r0, _, s0, _, t0, _ => (r0, s0, t0)
  | fuel + 1, r0, r1, s0, s1, t0, t1 =>
      if r1 = 0 then (r0, s0, t0)
      else
        let q : Int := (r0 / r1 : Nat)
        egcdTail fuel r1 (r0 % r1) s1 (s0 - q * s1) t1 (t0 - q * t1)

def egcdInt (a b : Int) : Int × Int × Int :=
  let (g, x, y) := egcdTail 70 a.natAbs b.natAbs 1 0 0 1
  let sx : Int := if a < 0 then -x else x
  let sy : Int := if b < 0 then -y else y
  ((g : Int), sx, sy)

def coList (x y r : Int) : List GZ :=
  let q := gpow4 (1, 4)
  let z := gpow4 (x, y)
  let nVal : Int := (17 * r) ^ 2
  let c00 := gmul (q.1,  q.2) (z.1,  z.2)
  let c01 := gmul (q.1,  q.2) (z.1, -z.2)
  let c10 := gmul (q.1, -q.2) (z.1,  z.2)
  let c11 := gmul (q.1, -q.2) (z.1, -z.2)
  [(c00.2, c00.1), (c01.2, c01.1), (c10.2, c10.1), (c11.2, c11.1), (0, nVal)]

def pairs4 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def getCo (co : List GZ) (i : Nat) : GZ :=
  (co[i]?).getD (0, 0)

def eqsPair (x y r : Int) (i j : Nat) : List GZ :=
  let co := coList x y r
  [(i, j, 4), (j, i, 4), (4, i, j)].flatMap fun (I, J, K) =>
    let cI := getCo co I
    let cJ := getCo co J
    let cK := getCo co K
    ([1, 2] : List Int).flatMap fun t =>
      ([1, -1] : List Int).flatMap fun e =>
        ([1, -1] : List Int).map fun f =>
          (t * cI.1 - e * cJ.1 - f * cK.1, t * cI.2 - e * cJ.2 - f * cK.2)

def eqsList (x y r : Int) : List GZ :=
  pairs4.flatMap fun (i, j) => eqsPair x y r i j

def rowBezoutMod625 (ab : GZ) : Bool :=
  let (g, m, n) := egcdInt ab.1 ab.2
  if g ≤ 0 then false
  else
    let u := ab.1 / g
    let v := ab.2 / g
    (ab.1 == g * u) && (ab.2 == g * v) && (u * m + v * n == 1) && ((u * u + v * v) % 625 != 0)

theorem len_eqsPair (x y r : Int) (i j : Nat) : (eqsPair x y r i j).length = 24 := by
  simp only [eqsPair, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil]

theorem len_eqsList (x y r : Int) : (eqsList x y r).length = 144 := by
  simp only [eqsList, pairs4, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, len_eqsPair]

theorem all_eqsList_of_pairs (x y r : Int)
    (h0 : (eqsPair x y r 0 1).all rowBezoutMod625 = true)
    (h1 : (eqsPair x y r 0 2).all rowBezoutMod625 = true)
    (h2 : (eqsPair x y r 0 3).all rowBezoutMod625 = true)
    (h3 : (eqsPair x y r 1 2).all rowBezoutMod625 = true)
    (h4 : (eqsPair x y r 1 3).all rowBezoutMod625 = true)
    (h5 : (eqsPair x y r 2 3).all rowBezoutMod625 = true) :
    (eqsList x y r).all rowBezoutMod625 = true := by
  simp only [eqsList, pairs4, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.all_append, h0, h1, h2, h3, h4, h5, Bool.and_self]

private theorem p3761_0 : (eqsPair 40 49 3761 0 1).all rowBezoutMod625 = true := by decide
private theorem p3761_1 : (eqsPair 40 49 3761 0 2).all rowBezoutMod625 = true := by decide
private theorem p3761_2 : (eqsPair 40 49 3761 0 3).all rowBezoutMod625 = true := by decide
private theorem p3761_3 : (eqsPair 40 49 3761 1 2).all rowBezoutMod625 = true := by decide
private theorem p3761_4 : (eqsPair 40 49 3761 1 3).all rowBezoutMod625 = true := by decide
private theorem p3761_5 : (eqsPair 40 49 3761 2 3).all rowBezoutMod625 = true := by decide

theorem normas_mod625_familia_3761 :
    (eqsList 40 49 3761).length = 144 ∧
    (eqsList 40 49 3761).all rowBezoutMod625 = true :=
  ⟨len_eqsList 40 49 3761, all_eqsList_of_pairs 40 49 3761 p3761_0 p3761_1 p3761_2 p3761_3 p3761_4 p3761_5⟩

#print axioms normas_mod625_familia_3761

end MILO.Codigo05.Bloque5
