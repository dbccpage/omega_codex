import Gln.GaussianModel.RankTwo.Planes.Codes.AdmissibleFamilies
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank
import Gln.GaussianModel.RankTwo.Planes.Equivalences

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Pascal Shadow Filter Topology
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {l : ℝ} {L : Lin} [World L] {W : AllFields τ L} {ι : τ → Type} {κ : Type} [Finite κ] {f : ∀ i, ι i → Pt → Qbar}

def digits [Heights] (ϱ : ℝ) : ℝ := |(Heights.exists_basis (Adele.cellSize * ϱ)).choose|

theorem digits_nonneg [Heights] (ϱ) : 0 ≤ digits ϱ := abs_nonneg _

theorem rk_triSpace [Basics] (F : Frame W (area τ)) (P : Board) : rk (F.sub (triSpace τ P)) = P.s * P.w / 2 :=
  F.rk_sub _ (by simpa only [Fintype.card_coe] using ratio_area (Basics.tendsto_card P.s.pos P.w.pos))

namespace Grid
variable (Γ : Grid) (F : Frame W (area τ)) {n : Ideal FldInt} (k : Letters.Level n) (P : Board)

abbrev values (f : ∀ i, ι i → Pt → Qbar) (i) : Matrix (Σ t, Γ.tile k P (τ.N i) t) (ι i) Qbar := .of fun a m => f i m a.2.1

structure Spans (f : ∀ i, ι i → Pt → Qbar) : Prop where
  int : AreInt P.pts P.α P.s P.w f
  adm : Entries Adm (Γ.values k P f)
  le : ∀ᶠ i in τ.𝒰, polys P.α (P.s * τ.N i) (P.w * τ.N i) ≤ .span Qbar (.range (f i))

variable [∀ i, Fintype (ι i)] [Letters.Clear n]

variable {Γ k P} in
theorem Spans.range_le (h : Γ.Spans k P f) {ι' : τ → Type} [∀ i, Fintype (ι' i)] {μ : Type} [Finite μ] (A : Space (area τ) ι' μ) (B : Space (area τ) ι κ) {g}
    (z : AreInt P.pts P.α P.s P.w g) (a : Entries Adm (Γ.values k P g)) :
    (F.op A (.pi (Γ.space τ k P)) (Γ.values k P g)).range ≤ (F.op B (.pi (Γ.space τ k P)) (Γ.values k P f)).range := by
  obtain ⟨K, _, z⟩ := z
  refine F.range_le_of_span _ _ _ a h.adm ((z.and h.le).mono fun i z v => ?_)
  have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft Qbar Qbar fun a : Σ t, Γ.tile k P (τ.N i) t => a.2.1) (z.2 (z.1 v).poly)
  rwa [← Set.range_comp] at this

variable [Heights]

omit [Letters.Clear n] in
variable (W) {P} in
theorem exists_spans (h : P.Bound l) : ∃ f : ∀ i, triangle (P.s * τ.N i) (P.w * τ.N i) → Pt → Qbar,
    Γ.Spans k P f ∧ Entries (W.Size ((digits Γ.side * l) • W.infty)) (Γ.values k P f) := by
  obtain ⟨K, _, H⟩ := (Heights.exists_basis (Adele.cellSize * Γ.side)).choose_spec P l h
  obtain ⟨f, H⟩ := skolem.1 (τ.tendsto_N.eventually H)
  have : Entries (W.Size ((digits Γ.side * l) • W.infty)) (Γ.values k P f) := fun x e => .of_conj K <| by
    filter_upwards [H, e] with i H ⟨u, v, e⟩
    have m := ((Γ.mem_tile k).1 u.2.2).2.2
    rw [← e]; refine ⟨(H.1 v).field _, (H.1 v).int _ m, fun σ =>
      (H.2.2 v _ m (fun j => (norm_le_pi_norm _ j).trans ((Γ.mem_tile k).1 u.2.2).1.norm_le) σ).trans ?_⟩
    have := h.pos
    gcongr; exact le_abs_self _
  exact ⟨f, ⟨⟨K, ‹_›, H.mono fun _ => And.left⟩, this.mono fun _ h => h.adm, H.mono fun _ H => H.2.1⟩, this⟩

variable [Basics]

def pascal : L.Sub (Γ.Tile n × Γ.Block P) :=
  (F.op (triSpace τ P) (.pi (Γ.space τ k P)) (Γ.values k P (Γ.exists_spans W k P.exists_bound.choose_spec).choose)).range

variable {P} in
theorem range_le_pascal (A : Space (area τ) ι κ) (z : AreInt P.pts P.α P.s P.w f) (a : Entries Adm (Γ.values k P f)) :
    (F.op A (.pi (Γ.space τ k P)) (Γ.values k P f)).range ≤ Γ.pascal F k P :=
  (Γ.exists_spans W k P.exists_bound.choose_spec).choose_spec.1.range_le F _ _ z a

variable {Γ k P} in
theorem Spans.pascal_eq (h : Γ.Spans k P f) (A : Space (area τ) ι κ) : Γ.pascal F k P = (F.op A (.pi (Γ.space τ k P)) (Γ.values k P f)).range :=
  have H := (Γ.exists_spans W k P.exists_bound.choose_spec).choose_spec.1
  (h.range_le F _ _ H.int H.adm).antisymm (Γ.range_le_pascal F k A h.int h.adm)

theorem rk_pascal_le : rk (Γ.pascal F k P) ≤ P.s * P.w / 2 := by
  obtain ⟨f, h, -⟩ := Γ.exists_spans W k P.exists_bound.choose_spec
  rw [h.pascal_eq F (triSpace τ P), ← F.image_sub _ _ h.adm]
  exact (Lin.Map.rk_image_le _ _).trans (rk_triSpace F P).le

theorem on_pascal : On F.sites (Γ.pascal F k P) ∧ Bdl (Γ.pascal F k P) :=
  have h := (Γ.exists_spans W k P.exists_bound.choose_spec).choose_spec.1.adm
  ⟨(F.on_op _ _ h).image (Class.top _), (F.bdl_hasMap_op _ _ h).image (Class.top _)⟩

theorem pascal_le : Γ.pascal F k P ≤ .pi fun t => F.sub (Γ.space τ k P t) :=
  (F.range_le_sub _ _ (Γ.exists_spans W k P.exists_bound.choose_spec).choose_spec.1.adm).trans_eq (Acts.sub_pi ..)

end Grid
end RankTwoForms.Planes.Codes
