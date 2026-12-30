import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.GenericPointFamily
import Gln.GaussianModel.SteinbergForms.Variety.Stars.ThinCellJets
import Gln.GaussianModel.SteinbergForms.Variety.Vanishing

noncomputable section

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}

structure Star (F : S.Ground) (W : Frame Ω G P) where
  (space ties : Ω.Sub Unit)
  (mass size : ℝ)
  sites : Set Site
  countable : sites.Countable
  apart : Disjoint W.sites sites
  mass_pos : 0 < mass
  leaves : ∃ (ι : Type) (_ : Fintype ι) (L : ι → Frame Ω G P) (α : ι → Cell G), (∀ i, L i ∈ F.frames ∧ S.Fits (L i) (α i) ∧ (L i).sites ⊆ sites) ∧
    Pairwise (fun i j => Disjoint (L i).sites (L j).sites) ∧ ∑ i, (L i).width ≤ (fun _ => size) ∧
      space = Stars.spaces L ∧ ties = Stars.starRelations W L α ∧ mass = Stars.jets L α

def cap (W : Frame Ω G P) : ℝ := W.unit * G.vol ((3 : ℝ) • W.width)

omit [Complete Ω] in
theorem cap_pos (W : Frame Ω G P) : 0 < cap W := mul_pos W.unit_pos (G.vol_pos (W.width_pos.smul three_pos))

namespace Star

variable {F : S.Ground} {W T : Frame Ω G P} (s r : Star F W) {α Φ : Cell G} {R : Set Site} {b ε δ : ℝ}

variable (F W) in
@[simps] def one : Star F W := ⟨⊤, ⊥, 1, 0, ∅, by simp, by simp, one_pos, Empty, inferInstance, nofun, nofun, nofun, nofun,
  by simp [Stars.spaces, Stars.starRelations, Stars.jets, Pi.le_def]⟩

@[simps] def leaf (m : T ∈ F.frames) (f : S.Fits T α) (z : α ≠ 0) (w : ∀ i, T.width i ≤ b) (c : R.Countable) (l : T.sites ⊆ R)
    (d : Disjoint W.sites R) : Star F W :=
  ⟨T.space, W.D T α, T.unit * α.area, b, R, c, d, mul_pos T.unit_pos (area_pos.2 z), Unit, inferInstance, fun _ => T, fun _ => α, fun _ => ⟨m, f, l⟩,
    Subsingleton.pairwise, by simpa [Stars.spaces, Stars.starRelations, Stars.jets, Pi.le_def, -Fin.forall_fin_two]⟩

@[simps] def mul (d : Disjoint s.sites r.sites) : Star F W where
  space := s.space ⊓ r.space
  ties := s.ties ⊔ r.ties
  mass := s.mass * r.mass
  size := s.size + r.size
  sites := s.sites ∪ r.sites
  countable := s.countable.union r.countable
  apart := s.apart.union_right r.apart
  mass_pos := mul_pos s.mass_pos r.mass_pos
  leaves := by
    obtain ⟨ι, _, L, α, h, p, w, a, b, c⟩ := s.leaves
    obtain ⟨κ, _, L', α', h', p', w', a', b', c'⟩ := r.leaves
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim L L', Sum.elim α α', ?_, ?_, (Fintype.sum_sum_type _).trans_le (add_le_add w w'), ?_, ?_, ?_⟩
    · rintro (i | i)
      exacts [⟨(h i).1, (h i).2.1, (h i).2.2.trans Set.subset_union_left⟩, ⟨(h' i).1, (h' i).2.1, (h' i).2.2.trans Set.subset_union_right⟩]
    · rintro (i | i) (j | j) n
      exacts [p (by simpa using n), d.mono (h i).2.2 (h' j).2.2, d.symm.mono (h' i).2.2 (h j).2.2, p' (by simpa using n)]
    · exact eq_of_forall_le_iff (by simp [a, a', Stars.spaces])
    · exact eq_of_forall_ge_iff (by simp [b, b', Stars.starRelations])
    · simp [c, c', Stars.jets]

theorem size_nonneg : 0 ≤ s.size := by
  obtain ⟨ι, _, L, α, h, p, w, -⟩ := s.leaves
  exact ((sum_nonneg fun i _ => (L i).width_pos.le).trans w) 0

theorem mass_le_one : s.mass ≤ 1 := by
  obtain ⟨ι, _, L, α, h, -, -, -, -, e⟩ := s.leaves
  simp only [e, Stars.jets, ← S.exc_K (h _).2.1 S.nonempty.some]
  exact prod_le_one₀ (fun _ _ => exc_nonneg ..) fun _ _ => (excess_le_rk₂ ..).trans (rk_le_one _)

theorem on_space : On s.sites s.space := by
  obtain ⟨ι, _, L, α, h, -, -, e, -⟩ := s.leaves
  exact e ▸ Class.finsetInf _ fun i _ => On.mono (L i).on_space (h i).2.2

theorem on_star_relations : On (W.sites ∪ s.sites) s.ties := by
  obtain ⟨ι, _, L, α, h, -, -, -, e, -⟩ := s.leaves
  exact e ▸ Class.finsetSup _ fun i _ => On.mono (W.on_D ..) (Set.union_subset_union_right _ (h i).2.2)

def Fits : Prop := W ∈ F.frames ∧ ∀ i, s.size ≤ W.width i

variable {s r}

theorem Fits.exists_isStar (f : s.Fits) : ∃ (ι : Type) (_ : Fintype ι) (L : ι → Frame Ω G P) (α : ι → Cell G), S.IsStar W L α ∧
    (∀ i, L i ∈ F.frames ∧ S.Fits W (α i)) ∧ ∑ i, (L i).width ≤ W.width ∧ s.space = Stars.spaces L ∧ s.ties = Stars.starRelations W L α ∧ s.mass = Stars.jets L α := by
  obtain ⟨ι, _, L, α, h, p, w, e⟩ := s.leaves
  replace w : _ ≤ W.width := w.trans f.2
  exact ⟨ι, _, L, α, ⟨F.subset f.1, (smul_sum.trans_le (sum_le_sum fun i _ => (h i).2.1.wide)).trans w, fun i => (h i).2.1,
    fun i => s.apart.mono_right (h i).2.2, p⟩, fun i => ⟨(h i).1, (h i).2.1.of_width_le (F.subset f.1)
      ((single_le_sum (fun i _ => (L i).width_pos.le) (mem_univ i)).trans w)⟩, w, e⟩

theorem Fits.const (f : s.Fits) : F.const s.ties := by
  obtain ⟨ι, _, L, α, h, m, -, -, e, -⟩ := f.exists_isStar
  exact e ▸ Class.finsetSup _ fun i _ => F.const_D f.1 (m i).1 (h.root i) (m i).2 (h.fits i)

theorem Fits.excess_star_le_mul_mass (f : s.Fits) : exc (W.space ⊓ s.space) s.ties ≤ cap W * s.mass := by
  obtain ⟨ι, _, L, α, h, -, w, a, b, c⟩ := f.exists_isStar
  rw [a, b, c]
  refine (S.star_le h).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.vol_mono ?_ ?_) W.unit_pos.le) (Stars.jets_nonneg L α))
  · exact add_nonneg W.width_pos.le (sum_nonneg fun i _ => add_nonneg (L i).width_pos.le (smul_nonneg S.bound_pos.le (α i).peak_nonneg))
  · rw [sum_add_distrib, ← smul_sum]; grw [w, h.wide]; exact Eq.le (by module)

theorem Fits.excess_star_jets [IsRich Ω] (f : s.Fits) (k : S.Fits W Φ) {x} (g : F.Generic x) :
    exc (W.space ⊓ s.space) (s.ties ⊔ W.K x Φ) = W.unit * Φ.area * s.mass := by
  obtain ⟨ι, _, L, α, h, m, -, a, b, c⟩ := f.exists_isStar
  let v : S.Var := ⟨F, x, g⟩
  have d (i) := v.dom_K (m i).1 (h.root i) (α i)
  have e (u : Finset ι) : v.jets W Φ (u.sup fun i => (L i).K v.pt (α i)) = (u.sup fun i => W.D (L i) (α i)) ⊔ W.K v.pt Φ := by
    induction u using cons_induction with
    | empty => simp [v.jets_bot f.1 k]
    | cons i u _ ih =>
      rw [sup_cons, sup_cons, v.jets_sup f.1 k (d i) (Class.finsetSup _ fun i _ => d i), ih, v.jets_K f.1 k (m i).1 (h.root i) (m i).2 (h.fits i),
        ← sup_sup_distrib_right]
  have := v.exc_inf_space_pow_jets_eq (Y := Stars.spaces L) f.1 k (Class.finsetSup (s := univ) _ fun i _ => d i) (Class.finsetInf _ fun i _ => F.const_space (m i).1)
    (Stars.on_spaces h.root)
  rw [e, pow_unit, inf_comm] at this
  rw [a, b, c, ← Stars.excess_kernels_eq_jets h (fun _ => le_rfl) x]; exact this

variable (s) in
def Near (ε : ℝ) (A B : Ω.Sub Unit) : Prop := ∀ r : Star F W, ∀ d, (s.mul r d).Fits → ∀ Z ≤ W.space ⊓ r.space, On s.sitesᶜ Z →
  exc (Z ⊓ A) (s.ties ⊔ r.ties ⊔ Z ⊓ B) ≤ cap W * r.mass * (ε * s.mass)

variable {A B A' B' : Ω.Sub Unit}

theorem Near.near_of_excess_le_mul_mass (a : On s.sites A) (b : On s.sites B) (e : exc A B ≤ ε * s.mass) : s.Near ε A B := fun r d f Z l o => by
  have k : r.Fits := ⟨f.1, fun i => (le_add_of_nonneg_left s.size_nonneg).trans (f.2 i)⟩
  have h := (excess_mono₃ l le_rfl).trans k.excess_star_le_mul_mass
  exact ((excess_mono₃ le_rfl (by order)).trans (excess_inf_le_mul₂ (Y := r.ties) o (by sites [r.on_star_relations, s.apart]) a b)).trans
    (mul_le_mul h e (exc_nonneg ..) ((exc_nonneg ..).trans h))

theorem Near.mul (h : s.Near ε A B) (k : r.Near δ A' B') (d) (b : On s.sites B) (l : B ≤ s.space) (a : On r.sites A') (l' : A' ≤ r.space) :
    (s.mul r d).Near (ε + δ) (A ⊓ A') (B ⊓ B') := fun t e f Z z o => by
  obtain ⟨e₁, e₂⟩ := Set.disjoint_union_left.1 e
  have w (i) : s.size + r.size + t.size ≤ W.width i := f.2 i
  rw [mul_sites] at o
  have p := h (r.mul t e₂) (d.union_right e₁) ⟨f.1, fun i => (add_assoc ..).ge.trans (w i)⟩ (Z ⊓ A') (by rw [mul_space]; order) (by sites)
  have q := k (s.mul t e₁) (d.symm.union_right e₂) ⟨f.1, fun i => show r.size + (s.size + t.size) ≤ _ by linarith [w i]⟩ (Z ⊓ B) (by rw [mul_space]; order) (by sites)
  simp only [mul_ties, mul_mass] at p q ⊢
  rw [← sup_assoc, inf_right_comm, inf_right_comm Z A'] at p
  rw [sup_left_comm, ← sup_assoc] at q
  simp only [← inf_assoc]
  generalize s.ties ⊔ r.ties ⊔ t.ties = D at *
  linarith [excess_triangle₄ (Z ⊓ A ⊓ A') (D ⊔ Z ⊓ B ⊓ A') (D ⊔ Z ⊓ B ⊓ B'), excess_sup_le₂ D (Z ⊓ B ⊓ A') (D ⊔ Z ⊓ B ⊓ B'),
    excess_eq_zero₂.2 (le_sup_left (a := D) (b := Z ⊓ B ⊓ B'))]

theorem Near.excess_kernel_inf_le_of_near (h : s.Near ε A B) (f : s.Fits) (x Φ) : exc (W.K x Φ ⊓ A) (s.ties ⊔ W.K x Φ ⊓ B) ≤ cap W * (ε * s.mass) := by
  simpa using h (one F W) (by simp) ⟨f.1, fun i => by simpa using f.2 i⟩ (W.K x Φ) (by simp) (On.compl (W.on_K ..) s.apart.symm)

variable (s) (X : Setup F) (𝓖 : Filter X.Y)

abbrev top : X.Y → Ω.Sub Unit := fun _ => s.space

structure Has (ε : ℝ) (V : X.Y → Ω.Sub Unit) : Prop where
  spanned : X.Spanned s.size s.sites (s.top X)
  on (y) : On s.sites (V y)
  le (y) : V y ≤ s.space
  near : ∃ A, X.Spanned s.size s.sites A ∧ (∀ y, A y ≤ s.space) ∧ ∀ᶠ y in 𝓖, s.Near ε (A y) (V y) ∧ s.Near ε (V y) (A y)

structure Moves (f : Profile G) (V : X.Y → Ω.Sub Unit) (f' : Profile G) (V' : X.Y → Ω.Sub Unit) : Prop where
  on (y) : On s.sites (V y)
  on' (y) : On s.sites (V' y)
  le (y) : W.K (X.pt y) (simplex f) ⊓ V y ≤ s.ties ⊔ W.K (X.pt y) (simplex f') ⊓ V' y

variable {s X 𝓖} {V V' U U' : X.Y → Ω.Sub Unit} {f g h k : Profile G}

theorem Has.of_spanned (h : X.Spanned s.size s.sites (s.top X)) (e : 0 ≤ ε) : s.Has X 𝓖 ε (s.top X) :=
  have n : s.Near ε s.space s.space := .near_of_excess_le_mul_mass s.on_space s.on_space (by simpa using mul_nonneg e s.mass_pos.le)
  ⟨h, fun _ => s.on_space, fun _ => le_rfl, _, h, fun _ => le_rfl, .of_forall fun _ => ⟨n, n⟩⟩

theorem Has.mul (h : s.Has X 𝓖 ε V) (k : r.Has X 𝓖 δ U) (d) : (s.mul r d).Has X 𝓖 (ε + δ) (V ⊓ U) := by
  obtain ⟨A, a, l, n⟩ := h.near
  obtain ⟨B, b, l', n'⟩ := k.near
  refine ⟨h.spanned.inf k.spanned d, fun y => Class.inf _ (On.inl (h.on y)) (On.inr (k.on y)), fun y => inf_le_inf (h.le y) (k.le y),
    _, a.inf b d, fun y => inf_le_inf (l y) (l' y), ?_⟩
  filter_upwards [n, n'] with y n n'
  exact ⟨n.1.mul n'.1 d (h.on y) (h.le y) (b.on y) (l' y), n.2.mul n'.2 d (a.on y) (l y) (k.on y) (k.le y)⟩

namespace Moves

theorem of_le (o : ∀ y, On s.sites (V y)) (o' : ∀ y, On s.sites (V' y)) (l : V ≤ V') (k : g ≤ f) : s.Moves X f V g V' :=
  ⟨o, o', fun y => le_sup_of_le_right (inf_le_inf (W.K_anti _ (simplex_mono k)) (l y))⟩

theorem refl (o : ∀ y, On s.sites (V y)) : s.Moves X f V f V := of_le o o le_rfl le_rfl

theorem mono (m : s.Moves X f V g V') (o : ∀ y, On s.sites (U y)) (o' : ∀ y, On s.sites (U' y)) (l : U ≤ V) (l' : V' ≤ U') : s.Moves X f U g U' :=
  ⟨o, o', fun y => by grw [l y, m.le y, l' y]⟩

theorem sup (m : s.Moves X f V g V') (n : s.Moves X f U g V') : s.Moves X f (V ⊔ U) g V' :=
  ⟨fun y => Class.sup _ (m.on y) (n.on y), m.on', fun y =>
    (Indep.inf_sup (On.indep (W.on_K ..) (m.on y) s.apart) (On.indep (W.on_K ..) (n.on y) s.apart)).trans_le (sup_le (m.le y) (n.le y))⟩

theorem mul (m : s.Moves X f V g V') (n : r.Moves X g U h U') (d) : (s.mul r d).Moves X f (V ⊓ U) h (V' ⊓ U') := by
  refine ⟨fun y => Class.inf _ (On.inl (m.on y)) (On.inr (n.on y)), fun y => Class.inf _ (On.inl (m.on' y)) (On.inr (n.on' y)), fun y => ?_⟩
  have a := s.apart; have b := r.apart
  simp only [Pi.inf_apply, mul_ties]
  grw [← inf_assoc, m.le y, Indep.sup_inf (by sites [s.on_star_relations, n.on y]) (by sites [W.on_K (X.pt y) (simplex g), m.on' y, n.on y]),
    inf_right_comm, n.le y, Indep.sup_inf (by sites [r.on_star_relations, m.on' y]) (by sites [W.on_K (X.pt y) (simplex h), m.on' y, n.on' y])]
  order

theorem mul' (m : s.Moves X g V h V') (n : r.Moves X f U g U') (d) : (s.mul r d).Moves X f (V ⊓ U) h (V' ⊓ U') :=
  ⟨fun y => Class.inf _ (On.inl (m.on y)) (On.inr (n.on y)), fun y => Class.inf _ (On.inl (m.on' y)) (On.inr (n.on' y)), fun y => by
    rw [inf_comm V, inf_comm V', mul_ties, sup_comm s.ties]; exact (n.mul m d.symm).le y⟩

end Moves

end SteinbergForms.HodgeMetricFramesVote.Star
