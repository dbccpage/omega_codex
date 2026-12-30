import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Tensor

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Product Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

namespace Product

theorem axes_disjoint {V V' : Vars c} (d : Disjoint V.sites V'.sites) : Disjoint V.axes V'.axes := disjoint_left.2 fun F m m' => by
  have p := F.width_pos
  have i := (On.indep (F.on_T (w := F.width / 2) (V.sites_subset m)) (F.on_T (w := F.width / 2) (V'.sites_subset m')) d).rk_inf
  have r := F.rk_T (half_le_self p.le)
  rw [max_eq_left (half_pos p).le] at r
  rw [inf_idem, show rk (F.T (F.width / 2)) = 1 / 2 from mul_left_cancel₀ p.ne' (by linarith)] at i
  norm_num at i

theorem exists_vars (V : α → Vars c) (d : Pairwise fun a b => Disjoint (V a).sites (V b).sites) :
    ∃ W : Vars c, W.axes = univ.biUnion (fun a => (V a).axes) ∧ ∀ a, V a ≤ W := by
  have e {a F} (m : F ∈ (V a).axes) : ∑ b, (V b).w F = (V a).w F :=
    Fintype.sum_eq_single a fun b n => (V b).junk (disjoint_right.1 (axes_disjoint (d n)) m)
  refine ⟨⟨univ.biUnion fun a => (V a).axes, fun F => ∑ a, (V a).w F, ?_, ?_, ?_, ?_⟩, rfl, fun a F m => ⟨mem_biUnion.2 ⟨a, mem_univ a, m⟩, e m⟩⟩ <;>
    simp only [mem_biUnion, mem_univ, true_and, not_exists]
  · rintro F G ⟨a, m⟩ ⟨b, m'⟩ n
    obtain rfl | h := eq_or_ne a b
    exacts [(V a).disjoint m m' n, (d h).mono ((V a).sites_subset m) ((V b).sites_subset m')]
  · exact fun ⟨a, m⟩ => e m ▸ (V a).pos m
  · exact fun ⟨a, m⟩ => e m ▸ (V a).lt m
  · exact fun n => sum_eq_zero fun a _ => (V a).junk (n a)

theorem keep_keep {V W : Vars c} (l : V ≤ W) (x) : W.keep (V.keep x) = V.keep x := funext fun F => by
  by_cases m : F ∈ V.axes
  exacts [by simp [Vars.keep_apply, (l m).1], by simp [Vars.keep_apply, m]]

variable (U) in
def select (i : α → β) : ShiftEquivariantMap (β → U) (α → U) := .pi fun a => .proj (i a)

@[simp] theorem select_apply (i : α → β) (x) (a) : select (c := c) U i x a = x (i a) := rfl

end Product

variable [c.spectrum.Growth]

namespace Piece
variable (P : α → Piece c U)

def Separate : Prop := ∃ S : α → Set Site, (Pairwise fun a b => Disjoint (S a) (S b)) ∧ ∀ a, (P a).Lies (S a)

variable {P} (d : Separate P)

include d in
theorem Separate.disjoint : Pairwise fun a b => Disjoint (P a).vars.sites (P b).vars.sites := let ⟨_, d, l⟩ := d; fun a b n => (d n).mono (l a).1 (l b).1

def Separate.vars : Vars c := (exists_vars _ d.disjoint).choose

theorem Separate.axes : d.vars.axes = univ.biUnion fun a => (P a).vars.axes := (exists_vars _ d.disjoint).choose_spec.1
theorem Separate.le (a) : (P a).vars ≤ d.vars := (exists_vars _ d.disjoint).choose_spec.2 a

include d in
theorem Separate.sum_keep (x : α → Axis c → c.spectrum.N) {a F} (m : F ∈ (P a).vars.axes) : ∑ b, (P b).vars.keep (x b) F = x a F := by
  rw [Fintype.sum_eq_single a fun b n => by simp [Vars.keep_apply, disjoint_right.1 (axes_disjoint (d.disjoint n)) m], Vars.keep_apply, ite_eq_left m]

variable (P) in
def productShiftEquivariantMap : ShiftEquivariantMap (α → U) (Axis c → c.spectrum.N) := ∑ a, (P a).vars.keep.comp ((P a).probe.comp (.proj a))

theorem Separate.fin (x a) : d.vars.Fin (productShiftEquivariantMap P x) (P a).lo ∧ d.vars.Fin (productShiftEquivariantMap P x) (P a).hi := by
  obtain ⟨S, s, l⟩ := id d
  have q := (P a).subq (x a)
  have e : ∀ F ∈ (P a).vars.axes, productShiftEquivariantMap P x F = (P a).probe (x a) F := fun F m => by simpa [productShiftEquivariantMap] using d.sum_keep _ m
  have o : S a ⊆ (d.vars.sites \ (P a).vars.sites)ᶜ := fun t m ⟨p, n⟩ => by
    obtain ⟨F, f, p⟩ := Set.mem_iUnion₂.1 p
    obtain ⟨b, -, f⟩ := mem_biUnion.1 (d.axes ▸ f)
    obtain rfl | h := eq_or_ne a b
    exacts [n (Vars.sites_subset _ f p), Set.disjoint_left.1 (s h) m ((l b).1 (Vars.sites_subset _ f p))]
  exact ⟨fin_extend (d.le a) e q.1 (q.3.trans q.4) (On.mono (l a).lo o), fin_extend (d.le a) e q.2 q.4 (On.mono (l a).hi o)⟩

def pi : Piece c (α → U) where
  vars := d.vars
  probe := productShiftEquivariantMap P
  lo := univ.inf (fun a => (P a).hi) ⊓ univ.sup fun a => (P a).lo
  hi := univ.inf fun a => (P a).hi
  form := .pi fun a => (P a).form
  subq x := by
    have h := (d.vars.Fin (productShiftEquivariantMap P x)).finsetInf (s := univ) fun a _ => (d.fin x a).2
    refine ⟨Class.inf _ h (Class.finsetSup _ fun a _ => (d.fin x a).1), h, inf_le_left, ?_⟩
    rw [pow_unit, Vars.amb, d.axes]
    refine Finset.le_inf fun F m => ?_
    obtain ⟨a, u, m⟩ := mem_biUnion.1 m
    rw [(d.le a m).2]
    exact (inf_le u).trans (((P a).subq 0).4.trans ((pow_unit _).le.trans (inf_le m)))

variable (P) in
structure Part (s : Finset α) (f : ShiftEquivariantMap (α → U) U₁) (Q : Piece c U₁) : Prop where
  axes : Q.vars.axes = s.biUnion fun a => (P a).vars.axes
  le : ∀ a ∈ s, (P a).vars ≤ Q.vars
  probe (x) : Q.vars.keep (Q.probe (f x)) = ∑ a ∈ s, (P a).vars.keep ((P a).probe (x a))
  form (x) : Q.form (f x) = ∑ a ∈ s, (P a).form (x a)
  hi : Q.hi = s.inf fun a => (P a).hi
  lo : Q.lo = s.inf (fun a => (P a).hi) ⊓ s.sup fun a => (P a).lo

theorem part_single (a : α) : Part P {a} (.proj a) (P a) := ⟨by simp, by simp, by simp, by simp, by simp, by simpa using ((P a).subq 0).3⟩

theorem part_pi (i : β ↪ α) (d : Separate fun b => P (i b)) : Part P (univ.map i) (select (c := c) U i) (pi d) where
  axes := d.axes.trans (by ext; simp)
  le := by simpa [pi] using d.le
  probe x := by simp [pi, productShiftEquivariantMap, keep_keep (d.le _)]
  form x := by simp [pi]
  hi := by rw [inf_map]; rfl
  lo := by rw [inf_map, sup_map]; rfl

theorem Part.isProd [DecidableEq α] {s : Finset α} {Q₁ : Piece c U₁} {Q₂ : Piece c U₂} {f₁ f₂} (p : Part P s f₁ Q₁) (q : Part P sᶜ f₂ Q₂) :
    (pi d).IsProd Q₁ Q₂ f₁ f₂ := by
  have le {V : Vars c} {s : Finset α} (e : V.axes = s.biUnion fun a => (P a).vars.axes) (l : ∀ a ∈ s, (P a).vars ≤ V) : V ≤ d.vars := fun F m => by
    obtain ⟨a, u, m⟩ := mem_biUnion.1 (e ▸ m)
    exact (l a u m).2 ▸ d.le a m
  have hi : univ.inf (fun a => (P a).hi) = s.inf (fun a => (P a).hi) ⊓ sᶜ.inf fun a => (P a).hi := by rw [← inf_union, union_compl]
  have lo : univ.sup (fun a => (P a).lo) = s.sup (fun a => (P a).lo) ⊔ sᶜ.sup fun a => (P a).lo := by rw [← sup_union, union_compl]
  refine ⟨le p.1 p.2, le q.1 q.2, by rw [p.1, q.1, ← union_biUnion, union_compl]; exact d.axes, ?_,
    fun x => by rw [p.probe, q.probe, sum_add_sum_compl]; simp [pi, productShiftEquivariantMap], fun x => by rw [p.form, q.form, sum_add_sum_compl]; simp [pi], ?_, ?_, ?_⟩
  · simp only [p.1, q.1, disjoint_biUnion_left, disjoint_biUnion_right]
    exact fun a m b n => axes_disjoint (d.disjoint (by rintro rfl; simp_all))
  · simp only [pi, p.lo, p.hi, q.lo, q.hi, hi, lo]; clear hi lo; order
  · obtain ⟨S, e, l⟩ := id d
    have u {a} (m : a ∈ s) : S a ⊆ ⋃ a ∈ s, S a := Set.subset_biUnion_of_mem m
    have v {a} (m : a ∈ sᶜ) : S a ⊆ (⋃ a ∈ s, S a)ᶜ := (Set.disjoint_iUnion₂_left.2 fun b n => e (by rintro rfl; simp_all)).subset_compl_left
    have h₁ := (On _).finsetInf (s := s) fun a m => On.mono (l a).hi (u m)
    have l₁ := (On _).finsetSup (s := s) fun a m => On.mono (l a).lo (u m)
    have h₂ := (On _).finsetInf (s := sᶜ) fun a m => On.mono (l a).hi (v m)
    have l₂ := (On _).finsetSup (s := sᶜ) fun a m => On.mono (l a).lo (v m)
    have e₁ := inf_sup_pow (On.indep_compl h₁ l₂) (On.indep_compl l₁ l₂)
    have e₂ := inf_sup_pow (On.indep_compl (Class.inf _ h₁ l₁) h₂).symm (On.indep_compl (Class.inf _ h₁ l₁) l₂).symm
    simp only [pow_unit] at e₁ e₂
    simp only [pi, p.lo, q.lo, hi, lo]
    refine le_trans ?_ (e₂.ge.trans (sup_comm ..).le)
    exact le_inf (le_sup_of_le_left (inf_le_left.trans inf_le_right))
      (le_trans (inf_le_inf_right _ (le_sup_of_le_left inf_le_left)) (e₁.ge.trans (sup_comm ..).le))
  · rw [p.hi, q.hi, ← hi]; exact (sup_inf_self ..).symm

end Piece

namespace Stages
variable (W : α → Stages c U I) (d : Pairwise fun a b => Disjoint (W a).sites (W b).sites)

include d in
theorem separate (n) (j : ∀ a, (W a n).J) : Piece.Separate fun a => W a n (j a) := ⟨_, d, fun a => (W a).lies ..⟩

open Classical in
@[reducible] def pi : Stages c (α → U) I where
  stage n := ⟨∀ a, (W a n).J, fun j => .pi (separate W d n j), fun j => ∏ a, (W a n).weight (j a), fun _ => prod_nonneg fun a _ => (W a n).nonneg _⟩
  sites := ⋃ a, (W a).sites
  countable := Set.countable_iUnion fun a => (W a).countable
  subset n j := Set.iUnion₂_subset fun F m => by
    obtain ⟨a, -, m⟩ := mem_biUnion.1 ((separate W d n j).axes ▸ m)
    exact Set.subset_iUnion_of_subset a ((Vars.sites_subset _ m).trans ((W a).subset ..))
  on_lo n j := Class.inf _ (Class.finsetInf _ fun a _ => On.mono ((W a).on_hi ..) (Set.subset_iUnion_of_subset a le_rfl))
    (Class.finsetSup _ fun a _ => On.mono ((W a).on_lo ..) (Set.subset_iUnion_of_subset a le_rfl))
  on_hi n j := Class.finsetInf _ fun a _ => On.mono ((W a).on_hi ..) (Set.subset_iUnion_of_subset a le_rfl)

def piProd (i : β ↪ α) (j : γ ↪ α) (h : Function.Bijective (Sum.elim i j)) : (pi W d).Prod (pi (fun b => W (i b)) (d.comp_of_injective i.injective))
    (pi (fun b => W (j b)) (d.comp_of_injective j.injective)) (select (c := c) U i) (select (c := c) U j) where
  fst n x b := x (i b)
  snd n x b := x (j b)
  bijective n := ((Equiv.piCongrLeft (fun a => (W a n).J) (.ofBijective _ h)).symm.trans (.sumPiEquivProdPi _)).bijective
  disjoint := Set.disjoint_iUnion_left.2 fun a => Set.disjoint_iUnion_right.2 fun b => d (h.1.ne (Sum.inl_ne_inr (a := a) (b := b)))
  left := Set.iUnion_subset fun _ => Set.subset_iUnion (fun a => (W a).sites) _
  right := Set.iUnion_subset fun _ => Set.subset_iUnion (fun a => (W a).sites) _
  piece n x := by
    classical
    have e : (univ.map i)ᶜ = univ.map j := by
      ext a
      have s (a b) : i a ≠ j b := h.1.ne (Sum.inl_ne_inr (a := a) (b := b))
      obtain ⟨a | a, rfl⟩ := h.2 a <;> simp [s, (s _ _).symm]
    exact (Piece.part_pi i _).isProd (separate W d n x) (e ▸ Piece.part_pi (P := fun a => W a n (x a)) j _)
  weight n x := (h.prod_comp fun a => (W a n).weight (x a)).symm.trans (Fintype.prod_sum_type _)

def piSplit (a : α) (j : γ ↪ α) (h : Function.Bijective (Sum.elim (fun _ : Unit => a) j)) :
    (pi W d).Prod (W a) (pi (fun b => W (j b)) (d.comp_of_injective j.injective)) (.proj a) (select (c := c) U j) where
  fst n x := x a
  snd n x b := x (j b)
  bijective n := (((Equiv.piCongrLeft (fun a => (W a n).J) (.ofBijective _ h)).symm.trans (.sumPiEquivProdPi _)).trans
    ((Equiv.piUnique _).prodCongr (.refl _))).bijective
  disjoint := Set.disjoint_iUnion_right.2 fun b => d (h.1.ne (Sum.inl_ne_inr (a := ()) (b := b)))
  left := Set.subset_iUnion_of_subset a le_rfl
  right := Set.iUnion_subset fun _ => Set.subset_iUnion (fun a => (W a).sites) _
  piece n x := by
    classical
    have e : {a}ᶜ = univ.map j := by
      ext b
      have s (b) : j b ≠ a := h.1.ne (Sum.inr_ne_inl (a := ()) (b := b))
      obtain ⟨b | b, rfl⟩ := h.2 b <;> simp [s]
    exact (Piece.part_single a).isProd (separate W d n x) (e ▸ Piece.part_pi (P := fun a => W a n (x a)) j _)
  weight n x := (h.prod_comp fun a => (W a n).weight (x a)).symm.trans ((Fintype.prod_sum_type _).trans (congrArg (· * _) (Fintype.prod_unique _)))

theorem plain_piProd (i : β ↪ α) (j : γ ↪ α) (h) : (piProd W d i j h).Plain := fun n x => by ext; simp [Piece.pi, piProd, h.2.forall]
theorem plain_piSplit (a : α) (j : γ ↪ α) (h) : (piSplit W d a j h).Plain := fun n x => by ext; simp [Piece.pi, piSplit, h.2.forall]

theorem _root_.GaussianFoundations.Points.Construction.Flat.Product.bijective_compl {α β : Type} (i : β ↪ α) :
    Function.Bijective (Sum.elim i (Function.Embedding.subtype (· ∉ Set.range i))) :=
  ⟨i.injective.sumElim Subtype.val_injective fun a b e => b.2 ⟨a, e⟩,
    fun a => (em (a ∈ Set.range i)).elim (fun ⟨b, e⟩ => ⟨.inl b, e⟩) fun h => ⟨.inr ⟨a, h⟩, rfl⟩⟩

theorem pi_induction (P : ∀ {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U], Stages c U I → Prop)
    [FiniteDimensional ℝ U] (empty : ∀ (α : Type) [Fintype α] [IsEmpty α] (W : α → Stages c U I) d, P (pi W d))
    (step : ∀ {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁] [FiniteDimensional ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
      [ShiftRightModule c.spectrum U₂] [FiniteDimensional ℝ U₂] (a) {V : Stages c U₁ I} {V' : Stages c U₂ I} {f f'} (p : V.Prod (W a) V' f f'),
        p.Plain → P V' → P V) :
    P (pi W d) := by
  classical
  generalize e : Fintype.card α = n
  induction n generalizing α with
  | zero => have := Fintype.card_eq_zero_iff.1 e; exact empty ..
  | succ n ih =>
    obtain ⟨a⟩ := Fintype.card_pos_iff.1 (n.succ_pos.trans_eq e.symm)
    have b := bijective_compl (.punit a)
    exact step a _ (plain_piSplit W d a _ b) (ih _ _ (fun a => step a.1) (by have := Fintype.card_of_bijective b; simp only [Fintype.card_sum, Fintype.card_unit] at this; omega))

end Stages
end GaussianFoundations.Points.Construction.Flat
