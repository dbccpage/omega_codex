import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GridBarrier
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericMargin
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.LocalMaximumPrinciple

noncomputable section
namespace SteinbergForms.Filling.Schwarz
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergForms.Leaf.Grids (Chamber flat)
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {n m : ℕ}

section
variable {U V C D : Set (Pt n)} {f G H : Pt n → ℝ} {ρ : Pt n → ℝ≥0} {x : Pt n} {E : ℝ}

def logs (V : Set (Pt n)) : Submodule ℝ (Pt n → ℝ) :=
  .span ℝ {G | ∃ s : Leaf.Stage, ∃ g ∈ s.polys n, Above V (‖g ·‖₊) ∧ ∀ z ∈ V, G z = lg ‖g z‖₊}

theorem logs_anti (l : U ⊆ V) : logs V ≤ logs U := Submodule.span_mono fun _ ⟨s, g, m, a, e⟩ => ⟨s, g, m, a.subset l, fun z i => e z (l i)⟩

theorem logs_congr (h : G ∈ logs V) (e : ∀ z ∈ V, H z = G z) : H ∈ logs V :=
  (Submodule.sub_mem_iff_left _ h).1 (Submodule.subset_span ⟨Classical.arbitrary _, 1, one_mem _, ⟨1, by simp⟩, by simpa [sub_eq_zero] using e⟩)

theorem mem_logs : Modulus V ρ → Above V ρ → (fun z => lg (ρ z)) ∈ logs V := fun ⟨f, ⟨q, l, h⟩, e⟩ ⟨c, p, k⟩ => by
  obtain ⟨u, ⟨s, a⟩, h⟩ := h c p
  obtain ⟨g, x, d, y, a⟩ := a _ (half_pos p)
  have eq (z) (m : z ∈ V) : ρ z = ‖g z‖₊ / ‖d z‖₊ := by
    have b := (Akin.of_le p l (h z m)).cases.resolve_right fun h => h.1.not_ge (e z m ▸ k z m)
    rw [e z m, nnnorm_toC] at b
    rw [b, ← nnnorm_div]; exact (Akin.of_lt ((a z m).2.trans_lt (half_lt_self p))).cases.resolve_right fun h => h.1.not_ge (b ▸ k z m)
  have A : Above V (‖g ·‖₊) := ⟨c, p, fun z m => (eq z m ▸ k z m).trans (div_le_self zero_le (a z m).1)⟩
  have B : Above V (‖d ·‖₊) := ⟨1, one_pos, fun z m => (a z m).1⟩
  exact logs_congr (sub_mem (Submodule.subset_span ⟨s, g, x, A, fun _ _ => rfl⟩) (Submodule.subset_span ⟨s, d, y, B, fun _ _ => rfl⟩)) fun z m =>
    eq z m ▸ log_div₂ (A.pos m).ne' (B.pos m).ne'

theorem const_mem_logs (c : ℝ) : (fun _ => c) ∈ logs V := logs_congr (Submodule.smul_mem _ (-c) (mem_logs (.pw 1) (.const (negPower_pos _)))) (by simp)

theorem exists_around (h : G ∈ logs V) : ∃ U ∈ around V, ∃ H, Harmonic U H ∧ ∀ z ∈ V, H z = G z := by
  refine Submodule.span_induction ?_ ⟨_, univ_mem, _, .const 0, fun _ _ => rfl⟩ ?_ ?_ h
  · rintro G ⟨s, g, m, ⟨c, p, l⟩, e⟩
    exact ⟨_, (Slow.poly m).gt l (half_lt_self p), _, .of_analytic ⟨s, .of_polys m⟩ ⟨_, half_pos p, fun _ h => le_of_lt h⟩, fun z m => (e z m).symm⟩
  · rintro _ _ - - ⟨_, a, _, h, e⟩ ⟨_, b, _, k, f⟩
    exact ⟨_, inter_mem a b, _, (h.subset inter_subset_left).add (k.subset inter_subset_right), fun z m => congr($(e z m) + $(f z m))⟩
  · rintro c _ - ⟨_, a, _, h, e⟩; exact ⟨_, a, _, h.const_mul c, fun z m => congr(c * $(e z m))⟩

theorem harmonic_of_logs (h : G ∈ logs V) : Harmonic V G := let ⟨_, a, _, h, e⟩ := exists_around h; (h.subset (subset_of_around a)).congr e

variable [NeZero n]

def Cusps (V C : Set (Pt n)) : Prop := ∃ T, Edge univ V T ∧
  ∀ (𝒰 : Ultrafilter (Pt n)) (t : Fin (2 * n - 1) → _), (∀ i, t i ∈ T) → Free 𝒰.1 t → ∀ᶠ z in 𝒰, z ∈ V → z ∈ C

theorem exists_cut {ι : Type} [Finite ι] {ρ : ι → Pt n → ℝ≥0} {T} (e : Edge univ V T) (k : ∀ i, Modulus V (ρ i)) (q : ι → ℚ) :
    ∃ S, Edge univ {z ∈ V | ∀ i, pw (q i) ≤ ρ i z} S ∧ ∀ t ∈ S, t ∉ T → ∀ z ∈ V, ‖t z‖₊ = 1 → ∃ i, ρ i z = pw (q i) := by
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ S, Edge univ {z ∈ V | ∀ i ∈ s, pw (q i) ≤ ρ i z} S ∧ ∀ t ∈ S, t ∉ T → ∀ z ∈ V, ‖t z‖₊ = 1 → ∃ i, ρ i z = pw (q i) by
    simpa using this .univ
  refine Finset.cons_induction ⟨T, by simpa, fun _ a b => (b a).elim⟩ ?_
  rintro i s _ ⟨S, e, h⟩
  obtain ⟨g, l, a⟩ := ((k i).div (.pw (q i)) (.const (negPower_pos _))).hasAnalyticLeadingTerm₂
  refine ⟨insert g⁻¹ S, ?_, forall_mem_insert.2 ⟨fun _ z v e => ⟨i, (eq_of_div_eq_one (by simpa [a z v] using e)).symm⟩, h⟩⟩
  convert e.ge (l.subset fun _ => And.left) using 1
  ext z; by_cases m : z ∈ V <;> simp [m, a, one_le_div, and_comm]

namespace Cusps

theorem affinoid : Cusps V C → Affinoid V | ⟨_, e, _⟩ => e.1
theorem mono : Cusps V C → (∀ z ∈ V, z ∈ C → z ∈ D) → Cusps V D | ⟨T, e, h⟩, l => ⟨T, e, fun 𝒰 t m f => (h 𝒰 t m f).mono fun z h v => l z v (h v)⟩

theorem peak : Cusps V C → Peaks V f E → H ∈ logs V → x ∈ V → ∃ z ∈ V, z ∈ C ∧ f x - H x - E ≤ f z - H z := fun ⟨T, e, h⟩ p k m =>
  let ⟨𝒰, t, m, o, l⟩ := p T e _ (harmonic_of_logs (neg_mem k)) x m
  (l.and (h 𝒰 t m o)).exists.imp fun _ h => ⟨h.1.1, h.2 h.1.1, h.1.2⟩

theorem cut {ι : Type} [Finite ι] {ρ : ι → Pt n → ℝ≥0} (h : Cusps V C) (k : ∀ i, Modulus V (ρ i)) (q : ι → ℚ) :
    Cusps {z ∈ V | ∀ i, pw (q i) ≤ ρ i z} {z | z ∈ C ∨ ∃ i, ρ i z = pw (q i)} := by
  obtain ⟨T, e, h⟩ := h
  obtain ⟨S, e, k⟩ := exists_cut e k q
  refine ⟨S, e, fun 𝒰 t m f => ?_⟩
  by_cases! o : ∀ j, t j ∈ T; · exact (h 𝒰 t o f).mono fun z h m => .inl (h m.1)
  obtain ⟨j, o⟩ := o
  exact (f.eventually_norm j).mono fun z e v => .inr (k _ (m j) o z v.1 e)

theorem exists_fence {ι : Type} [Finite ι] {ρ : ι → Pt n → ℝ≥0} (h : Cusps V C) (k : ∀ i, Modulus V (ρ i)) (m : x ∈ V) (p : ∀ i, ρ i x ≠ 0) {r : ℝ} (o : 0 < r) :
    ∃ U ⊆ V, x ∈ U ∧ Cusps U {z | z ∈ C ∨ ∃ i, lg (ρ i z) - lg (ρ i x) ≤ -r} ∧
      ∀ i, (fun z => lg (ρ i z) - lg (ρ i x)) ∈ logs U ∧ ∀ z ∈ U, pw (2 * r) * ρ i x ≤ ρ i z := by
  choose q a b using fun i => exists_rat_btwn (show r - lg (ρ i x) < 2 * r - lg (ρ i x) by linarith)
  refine ⟨_, sep_subset .., ⟨m, fun i => (negPower_anti (by linarith [a i])).trans_eq (powNeg_neg_log (p i))⟩,
    (h.cut k q).mono fun z _ => .imp_right (.imp fun i e => by rw [e, log_negPower]; linarith [a i]), fun i =>
    ⟨sub_mem (mem_logs ((k i).subset (sep_subset ..)) ⟨_, negPower_pos _, fun _ m => m.2 i⟩) (const_mem_logs _), fun z m => le_trans ?_ (m.2 i)⟩⟩
  rw [← powNeg_neg_log (p i), ← pw_add]; exact negPower_anti (b i).le

end Cusps
end

variable (v : Leaf.Vertex m) {K U V C : Set (Pt (m + 1))} {𝒜 : Set (Set (Pt (m + 1)))} {μ : ℚ}

def Readable (V : Set (Pt (m + 1))) : Prop := Leaf.Bounded V ∧ ∀ k a, Leading V fun z => z.form k a / v.form k 0 z

def HasSmallGenericComponents (K : Set (Pt (m + 1))) (𝒜 : Set (Set (Pt (m + 1)))) (μ : ℚ) : Prop := ∃ T ∈ v.generic, ∀ x ∈ T, x ∈ K → ∃ V ∈ 𝒜, x ∈ V ∧
  ∃ g, ∃ q > (0 : ℚ), Analytic V g ∧ (∀ z ∈ V, z ∈ T → pw q ≤ ‖g z‖₊) ∧
    (∀ z ∈ V, z ∈ v.piece 1 μ → ‖g z‖₊ ≤ 1) ∧ Edge {z ∈ v.piece 1 μ | pw (2 * q) ≤ ‖g z‖₊} V ∅

variable {v}

theorem Readable.subset (h : Readable v V) (l : U ⊆ V) : Readable v U := ⟨h.1.subset l, fun k a => (h.2 k a).subset l⟩
theorem Readable.dist (h : Readable v V) (y) : Modulus V (‖·.base - y‖₊) := ⟨_, h.1.leading_tilt y, by simp⟩

theorem Readable.monomial (h : Readable v V) {g} (k : g ∈ v.monomials 1) : Modulus V g := by
  refine Submonoid.closure_induction ?_ ⟨1, .const 1, by simp⟩ (fun _ _ _ _ => .mul) k
  rintro _ (⟨q, rfl⟩ | ⟨k, a, rfl⟩ | ⟨y, rfl⟩ | rfl)
  exacts [.pw q, .of_leading (h.2 k a), h.dist y, ⟨1, .const 1, by simp⟩]

theorem Readable.coord (h : Readable v V) : ∀ j, Modulus V (‖v.coord j ·‖₊)
  | none => .of_leading (((h.1.leading_coord v.centre).mul (.const (toC (scalar v.depth))⁻¹)).congr fun _ _ => (div_eq_mul_inv ..).symm)
  | some (k, i) => ⟨_, h.2 k (v.row k i.succ), fun z m => by simp [Grids.nnnorm_row (h.1.log_ne m), Vertex.coord]⟩

theorem Readable.cusps (h : Readable v V) (p : 0 ≤ μ) {g} {q : ℚ} (an : Analytic V g) (e : Edge {z ∈ v.piece 1 μ | pw q ≤ ‖g z‖₊} V ∅) (c : Chamber v 1 μ U C) :
    Cusps {z ∈ V ∩ U | pw q ≤ ‖g z‖₊} {z | z ∈ C ∨ ‖g z‖₊ = pw q} := by
  have u := c.subset
  obtain ⟨ι, _, a, b, eq, M, c⟩ := c
  choose r R using fun i => show ∃ q : ℚ, ∀ z ∈ U, pw q < b i z from
    let ⟨_, p, l⟩ := (M i).2.2; let ⟨q, _, h⟩ := exists_btwn p; ⟨q, fun z m => h.trans_le (l z m)⟩
  have W : Walled _ V {z | z ∈ U → z ∈ C ∨ ‖g z‖₊ = pw q} := ⟨∅, e, by simp⟩
  obtain ⟨T, W, B⟩ := (((W.ge (fun _ => μ) h.coord fun z _ j e i => .inl (c z i (.inl fun ν l m => l.not_ge (negPower_le_negPower.1 ((m.2.1 j).1.trans e.le))))).all
    (fun j => ⟨(h.coord j).subset fun _ => And.left, .pw (-μ), .const (negPower_pos _)⟩) fun z _ _ j e i =>
      .inl (c z i (.inl fun ν l m => l.not_ge (by simpa using e.ge.trans (m.2.1 j).2)))).ge
    (fun _ : Unit => q) (fun _ => (Modulus.of_analytic an).subset fun _ m => m.1.1) fun _ _ _ e _ => .inr e).ge r
    (fun i => (h.monomial (M i).2.1).subset fun _ m => m.1.1.1) fun z _ i e m => ((R i z m).ne' e).elim
  obtain ⟨f, W, k⟩ := Walled.exists_edge W fun i => ⟨(h.monomial (M i).1).subset fun _ m => m.1.1.1.1, (h.monomial (M i).2.1).subset fun _ m => m.1.1.1.1,
    _, negPower_pos _, fun _ m => m.2 i⟩
  have mem {z} (m : z ∈ {z ∈ V ∩ U | pw q ≤ ‖g z‖₊}) : (((z ∈ V ∧ ∀ j, pw μ ≤ ‖v.coord j z‖₊) ∧ ∀ j, ‖v.coord j z‖₊ ≤ pw (-μ : ℚ)) ∧ ∀ _ : Unit, pw q ≤ ‖g z‖₊) ∧
      ∀ i, pw (r i) ≤ b i z := ⟨⟨⟨⟨m.1.1, fun j => ((u m.1.2).2.1 j).1⟩, fun j => by simpa using ((u m.1.2).2.1 j).2⟩, fun _ => m.2⟩, fun i => (R i z m.1.2).le⟩
  refine ⟨T ∪ range f, .subset (S := {z ∈ v.piece 1 μ | pw q ≤ ‖g z‖₊}) ?_ fun _ m => ⟨u m.1.1.2, m.1.2⟩, fun 𝒰 t m F => ?_⟩
  · convert W using 1
    exact Subset.antisymm (fun z m => ⟨mem m, (eq ▸ m.1.2).2⟩) fun z ⟨⟨⟨⟨⟨m, x⟩, y⟩, o⟩, _⟩, l⟩ =>
      ⟨⟨m, eq ▸ ⟨⟨h.1.log_ne m, fun j => ⟨x j, by simpa using y j⟩, by simpa⟩, l⟩⟩, o ()⟩
  filter_upwards [eventually_all.2 F.eventually_norm] with z o x
  by_contra n
  choose i e using fun j => (m j).resolve_left fun y => n (B _ y z (mem x) (o j) x.1.2)
  have := ncard_le_ncard_of_injOn (s := univ) (t := {i | a i z = b i z}) i (fun j _ => k _ z (mem x) (e j ▸ o j)) fun j _ j' _ h =>
    free_injective F (by rw [← e, h, e])
  exact n (.inl (c z x.1.2 (.inr (le_trans (by simp; omega) this))))

end SteinbergForms.Filling.Schwarz
