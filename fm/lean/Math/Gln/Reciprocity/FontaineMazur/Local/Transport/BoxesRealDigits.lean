import Gln.Reciprocity.FontaineMazur.Local.Transport.Boxes

noncomputable section

open NumberField Real Filter MeasureTheory Function FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {B : Base} {r w : ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)]
  {𝔔 : Ideal (𝓞 Ω)} {s : Situation T.toSites q} {v : T.Place} {N : ℕ → Level Ω} {P : Situation T.toSites q → Prop}
  {j : ℕ → ℕ} {ε : ℝ} {D : Radii B}

abbrev precision (h : ℝ) (k : ℕ) : ℕ := ⌊exp (h * k) - 1⌋₊ + 1

theorem log_precision_le (h : ℝ) (k : ℕ) : log (precision h k) ≤ |h| * k := by
  rw [log_le_iff_le_exp (by positivity), Nat.cast_succ, ← le_sub_iff_add_le]
  refine le_trans ?_ (Nat.floor_le (sub_nonneg.2 (one_le_exp (by positivity))))
  gcongr; exact le_abs_self h

theorem le_log_precision (h : ℝ) (k : ℕ) : h * k - 1 ≤ log (precision h k) := by
  rw [le_log_iff_exp_le (by positivity), exp_sub, div_le_iff₀ (exp_pos _), Nat.cast_succ]
  nlinarith [Nat.lt_floor_add_one (exp (h * k) - 1), add_one_le_exp 1, ⌊exp (h * k) - 1⌋₊.cast_nonneg (α := ℝ)]

instance (h : ℝ) : s.scale.Moderate fun k => ZMod (precision h k) :=
  s.moderate |h| fun k => by rw [Nat.card_zmod]; linarith [log_precision_le h k, abs_nonneg h]

variable (r) in
abbrev RealReg (h : ℝ) (k : ℕ) := Matrix (Fin r) (Fin r) (ZMod (precision h k) × ZMod (precision h k))

instance (h : ℝ) : s.scale.Moderate (RealReg r h) :=
  inferInstanceAs (s.scale.Moderate fun k => Fin r → Fin r → ZMod (precision h k) × ZMod (precision h k))

namespace FarBoxes

variable (Z : FarBoxes T q w R) (ι : InfinitePlace B.E) (U : K → Matrix (Fin r) (Fin r) ℂ)

variable (s j ε D) in
structure IsFineBox {h : ℝ} (Y : ∀ k, Pt K → G.points.Point (AdicReg B r k × RealReg r h k)) : Prop extends
    T.IsBoxFamily s (fun k => acts k R) Y where
  lift : ∀ (E : s.Model G) {m}, (E.pair m 0 ∈ E.group fun k => Z.point D k (s.point k)) →
    ∃ z, E.pair m z ∈ E.group fun k => Y k (s.point k)
  graph : ∀ (E : s.Model G) {φ : ℕ → Pt K} {z}, (∀ k, (φ k).u = j k * log q) →
    (E.pair 0 z ∈ E.group fun k => Y k (s.point k * φ k)) → z = 0
  kernel : ∀ (E : s.Model G) {φ : ℕ → Pt K} {m}, (∀ k, (φ k).u = j k * log q) →
    (E.pair m 0 ∈ E.group fun k => Y k (s.point k * φ k)) → E.pair (E.map (fun k => acts k R (T.gal (φ k).sheet)) m) 0 ∈
      E.group fun k => Z.point (D + ε • growth q B w - Pi.single ι h) k (s.point k)
  exists_act : ∀ E : s.Model G, ∃ act : Matrix (Fin r) (Fin r) ℂ →+* AddMonoid.End (E.El (RealReg r h)),
    (∀ X, E.IsDefHom (act X) ∧ E.rank (act X) ≤ len E (r * X.rank * (2 * h))) ∧
    ∀ x : ℕ → Pt K, (∀ k, s.u k ≤ (x k).u) → ∀ m z,
      (∀ a, (E.pair m z ∈ E.group fun k => Y k (x k)) →
        E.pair ((fun _ : ℕ => algebraMap _ B.Adic a) • m) (act (B.emb a ι • 1) z) ∈ E.group fun k => Y k (x k)) ∧
      ∀ g : Pt K, 0 ≤ g.u → (E.pair m z ∈ E.group fun k => Y k (x k * g)) →
        E.pair (E.map (fun k => acts k R (T.gal g.sheet)) m) (act ((exp (w / 2 * g.u) : ℂ) • U g.sheet) z) ∈
          E.group fun k => Y k (x k)

def HasRealDigits : Prop :=
  ∀ ⦃D : Radii B⦄ ⦃h ε : ℝ⦄ ⦃j⦄, 0 < h → 0 < ε → (∀ S, HasRate S j ε) → 4 * h < degree D →
    degree (D + ε • growth q B w) < B.unit → ∃ Y : ∀ k, Pt K → G.points.Point (AdicReg B r k × RealReg r h k),
      T.IsRegularFamily Z.level (fun k => precision h k) Y ∧ ∀ᶠ s in T.generic q, Z.IsFineBox s j ε D ι U Y

end FarBoxes

end FontaineMazurTheory.Local.Transport
