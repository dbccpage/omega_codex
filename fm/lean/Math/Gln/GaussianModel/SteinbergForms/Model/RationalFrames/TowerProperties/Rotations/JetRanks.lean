import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Actions
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.ProductErrors

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open SteinbergRankThree (JetPiece)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {p q : JetPiece Ω} {E : Cell G} {R : Set Site} {T : Frame Ω G P} {Y Z A : Ω.Sub Unit}

noncomputable def sizeOn (E : Cell G) (p : JetPiece Ω) : ℝ := v.acts E (p.src ⊔ p.rel) p.ker - v.acts E p.rel p.ker

@[simps] def equation (T T' : Frame Ω G P) (α : Cell G) (U : Ω.Sub Unit) (u u' : G) : JetPiece Ω := ⟨U, T.K (u • v.pt) α, T'.K (u' • v.pt) α⟩

variable {v} in
theorem JetEmb.sizeOn_eq (D : v.JetEmb E R) (f : v.field p.ker) (o : p.In (On Rᶜ)) : v.sizeOn E p = exc p.src (p.rel ⊔ D.emb p.ker) := by
  rw [sizeOn, D.acts_eq f o.ker (Class.sup _ o.src o.rel), D.acts_eq f o.ker o.rel, SteinbergRankThree.Rotations.excess_sup_sub]

theorem excess_eq_sizeOn (m : T ∈ v.frames) (e : S.Fits T E) (f : v.field p.ker) (o : p.In (On T.sitesᶜ)) :
    exc (p.src ⊓ T.space) (p.rel ⊔ v.jets T E p.ker) = T.unit * E.area * v.sizeOn E p := by
  have l : v.jets T E p.ker ≤ T.space := by simpa using v.jets_le T E p.ker
  rw [sizeOn, mul_sub, ← v.excess_jets_eq_acts m e ⟨f, o.ker⟩ (Class.sup _ o.src o.rel), ← v.excess_jets_eq_acts m e ⟨f, o.ker⟩ o.rel,
    sup_inf_pow (Frame.off_indep_space o.src) (Frame.off_indep_space o.rel), SteinbergRankThree.Rotations.excess_sup_sub, ← Jets.excess_inf_of_le₅ inf_le_right,
    sup_comm, sup_inf_assoc_of_le _ l, sup_comm]
  simp

variable (e : S.IsCell E) (f : v.field p.ker)
include e f

theorem sizeOn_nonneg : 0 ≤ v.sizeOn E p := sub_nonneg.2 (v.acts_mono e f f le_sup_right le_rfl)

theorem sizeOn_le (g : v.field q.ker) : v.sizeOn E p ≤ exc p.src (q.src ⊔ p.rel) + v.sizeOn E q + exc q.rel p.rel + exc q.ker p.ker := by
  obtain ⟨R, -, r, o⟩ := On.exists_countable_family (X := ![p.src, p.rel, p.ker, q.src, q.rel, q.ker]) (S := .univ) (by simp)
  obtain ⟨U, D, d⟩ := v.exists_jetEmb e r
  replace o (i) := On.mono (o i) d.subset_compl_left
  have a : On Uᶜ p.ker := o 2
  have b : On Uᶜ q.ker := o 5
  rw [D.sizeOn_eq f ⟨o 0, o 1, a⟩, D.sizeOn_eq g ⟨o 3, o 4, b⟩, ← D.emb.exc_apply_apply (X := q.ker) (Y := p.ker) ⟨g, b⟩ ⟨f, a⟩]
  have := excess_sup_sup q.src (p.rel ⊔ D.emb p.ker) p.rel (p.rel ⊔ D.emb p.ker)
  have := excess_triangle₄ p.src (q.src ⊔ p.rel) (p.rel ⊔ D.emb p.ker)
  have := excess_triangle₄ q.src (q.rel ⊔ D.emb q.ker) (p.rel ⊔ D.emb p.ker)
  have := excess_sup_sup q.rel (D.emb q.ker) p.rel (D.emb p.ker)
  have : exc (q.src ⊔ p.rel) (p.rel ⊔ D.emb p.ker) = exc q.src (p.rel ⊔ D.emb p.ker) := by simp [exc, sup_assoc]
  linarith

omit f in
theorem exists_jetEmb_pieces (p q : JetPiece Ω) : ∃ (U : _) (_ : v.JetEmb E U), p.In (On Uᶜ) ∧ q.In (On Uᶜ) := by
  obtain ⟨R, -, r, o⟩ := On.exists_countable_family (X := ![p.src, p.rel, p.ker, q.src, q.rel, q.ker]) (S := .univ) (by simp)
  obtain ⟨U, D, d⟩ := v.exists_jetEmb e r
  replace o (i) := On.mono (o i) d.subset_compl_left
  exact ⟨U, D, ⟨o 0, o 1, o 2⟩, o 3, o 4, o 5⟩

theorem sizeOn_const (c : v.const Z) : v.sizeOn E ⟨p.src, p.rel ⊔ Z, p.ker⟩ = v.sizeOn E ⟨p.src, p.rel, Z ⊔ p.ker⟩ := by
  obtain ⟨U, D, a, b, k, z⟩ := v.exists_jetEmb_off e p.src p.rel p.ker Z
  rw [D.sizeOn_eq (p := ⟨p.src, p.rel ⊔ Z, p.ker⟩) f ⟨a, Class.sup _ b z, k⟩, 
    D.sizeOn_eq (p := ⟨p.src, p.rel, Z ⊔ p.ker⟩) (Class.sup _ (v.const_le c) f) ⟨a, b, Class.sup _ z k⟩, D.emb.map_sup ⟨v.const_le c, z⟩ ⟨f, k⟩, D.const c z, sup_assoc]

theorem sizeOn_mul_rel (o : p.In (On R)) (y : On Rᶜ Y) (z : On Rᶜ Z) : v.sizeOn E (p * ⟨Y, Z, ⊥⟩) = v.sizeOn E p * exc Y Z := by
  obtain ⟨U, D, ⟨a, b, k⟩, uy : On _ Y, uz : On _ Z, -⟩ := v.exists_jetEmb_pieces e p ⟨Y, Z, ⊥⟩
  obtain ⟨s, r, o⟩ := o
  have := D.on f k o
  rw [D.sizeOn_eq f ⟨a, b, k⟩, D.sizeOn_eq (by simpa) (.mul ⟨a, b, k⟩ ⟨uy, uz, Class.bot _⟩),
    ← Maass.excess_inf_sup_of_on_compl₂ (S := U ∪ R) (by sites) (by sites) (by sites) (by sites)]
  simp [sup_right_comm]

theorem sizeOn_mul_ker (c : v.const Y) (g : v.field A) (o : p.In (On R)) (y : On Rᶜ Y) (a : On Rᶜ A) :
    v.sizeOn E (p * ⟨Y, ⊥, A⟩) = v.sizeOn E p * exc Y A := by
  obtain ⟨U, D, u, uy : On _ Y, -, ua : On _ A⟩ := v.exists_jetEmb_pieces e p ⟨Y, ⊥, A⟩
  have h {X N B : Ω.Sub Unit} (n : v.const N) (b : v.field B) (x : (On R ⊓ On Uᶜ) X) (oN : (On Rᶜ ⊓ On Uᶜ) N) (oB : (On Rᶜ ⊓ On Uᶜ) B) :
      exc (X ⊓ N) (D.emb p.ker ⊔ D.emb B) = v.acts E X p.ker * exc N B := by
    rw [← v.acts_mul e f n b x.1 o.ker oN.1 oB.1, pow_unit, pow_unit, D.acts_eq (Class.sup _ f b) (Class.sup _ u.ker oB.2) (Class.inf _ x.2 oN.2),
      D.emb.map_sup ⟨f, u.ker⟩ ⟨b, oB.2⟩]
  have h₁ := h (X := p.src ⊔ p.rel) c g (Class.sup _ ⟨o.src, u.src⟩ ⟨o.rel, u.rel⟩) ⟨y, uy⟩ ⟨a, ua⟩
  have h₂ := h c g ⟨o.rel, u.rel⟩ ⟨y, uy⟩ ⟨a, ua⟩
  have h₃ := h (Class.top _) g ⟨o.rel, u.rel⟩ (Class.top _) ⟨a, ua⟩
  have h₄ := h (Class.top _) (Class.sup _ g (v.const_le c)) ⟨o.rel, u.rel⟩ (Class.top _) (Class.sup _ ⟨a, ua⟩ ⟨y, uy⟩)
  rw [D.emb.map_sup ⟨g, ua⟩ ⟨v.const_le c, uy⟩, D.const c uy, ← sup_assoc, sup_comm A, Jets.excess_sup_eq_sub₄ ⊤, top_sup_eq] at h₄
  rw [Indep.sup_inf (On.indep_compl o.src y) (On.indep_compl o.rel y)] at h₁
  rw [D.sizeOn_eq (p := p * ⟨Y, ⊥, A⟩) (Class.sup _ f g) (u.mul ⟨uy, Class.bot _, ua⟩), sizeOn]
  simp only [SteinbergRankThree.JetPiece.mul_src, SteinbergRankThree.JetPiece.mul_rel, SteinbergRankThree.JetPiece.mul_ker, D.emb.map_sup ⟨f, u.ker⟩ ⟨g, ua⟩, sup_bot_eq, inf_top_eq] at h₃ h₄ ⊢
  generalize D.emb p.ker ⊔ D.emb A = M, exc Y A = x, exc ⊤ A = t at h₁ h₂ h₃ h₄ ⊢
  have i : exc p.rel (M ⊔ Y) ≤ exc p.rel (p.src ⊓ Y ⊔ p.rel ⊓ Y ⊔ M) := excess_mono₃ le_rfl (sup_le (le_sup_of_le_right (by simp)) le_sup_left)
  have j : exc p.rel (p.src ⊓ Y ⊔ p.rel ⊓ Y ⊔ M) ≤ exc p.rel (p.rel ⊓ Y ⊔ M) := excess_mono₃ le_rfl (sup_le_sup_right le_sup_right _)
  have d : p.rel ⊔ (p.rel ⊓ Y ⊔ M) = p.rel ⊔ M := by rw [← sup_assoc, sup_inf_self]
  have b : p.rel ⊔ (p.src ⊓ Y ⊔ p.rel ⊓ Y ⊔ M) = p.src ⊓ Y ⊔ (p.rel ⊔ M) := by rw [sup_assoc, sup_left_comm, d]
  simp only [exc, b, d] at h₁ h₂ h₃ h₄ i j ⊢; linarith

end SteinbergForms.Variety.Var
