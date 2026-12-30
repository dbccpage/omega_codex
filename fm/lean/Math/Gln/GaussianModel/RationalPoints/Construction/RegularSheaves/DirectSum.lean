import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.AmbientSheaf
import Gln.GaussianModel.RationalPoints.HardConstants.Maass.Complement

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Lin.Sub Filter Topology Regular
variable {L : Lin} [World L] {ι κ I σ : Type} [Finite ι] [Finite κ] [Fintype σ]

namespace Regular

theorem rk_sup_le_sum (s : Finset I) (C : I → L.Sub ι) : rk (s.sup C) ≤ ∑ a ∈ s, rk (C a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => grw [sup_cons, rk_sup_le, h, sum_cons]

theorem direct_subset {C : σ → L.Sub ι} (h : ∑ a, rk (C a) = rk (univ.sup C)) (s : Finset σ) : ∑ a ∈ s, rk (C a) = rk (s.sup C) := by
  classical
  rw [← sum_add_sum_compl s, ← union_compl s, sup_union] at h
  linarith [rk_sup_le_sum s C, rk_sup_le_sum sᶜ C, rk_sup_le (s.sup C) (sᶜ.sup C)]

theorem pi_eq_sup [DecidableEq σ] (Y : σ → L.Sub ι) : Lin.Sub.pi Y = univ.sup fun a => .pi fun b => if b = a then Y a else ⊥ := by
  refine Eq.trans ?_ (apply_sup_eq_sup_comp (f := fun a b => if b = a then Y a else ⊥) Lin.Sub.pi pi_sup pi_bot)
  exact congrArg _ (funext fun b => by simp [Finset.sup_apply, sup_ite, Finset.filter_eq])

variable (L ι σ) in
theorem exists_total : ∃ f : Mat (σ × ι) ι, ∀ Y : σ → L.Sub ι, (Lin.Sub.pi Y).map f = univ.sup Y := by
  classical
  refine ⟨.of fun x i => ∑ a, x (a, i), fun Y => le_antisymm (map_le_iff.2 fun x h => ?_) (Finset.sup_le fun a _ y h => ?_)⟩
  · simpa [Finset.sum_fn] using sum_mem (t := univ) fun a m => le_sup (f := Y) m (mem_pi.1 h a)
  · exact Lin.Sub.mem_map.2 ⟨fun p => if p.1 = a then y p.2 else 0, Lin.Sub.mem_pi.2 fun b => by by_cases e : b = a <;> simp [e, h], by simp⟩

end Regular

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth]

namespace Vars
variable {V V' : Vars c} {Y Y' : L.Sub ι} {G Q : L.Sub Unit} {A : Set Site}

theorem Exact.direct {C Y : σ → L.Sub ι} {χ : σ → _} (h : ∀ a, V.Exact (Y a) (χ a)) (k : ∀ a, V.Coef (C a)) (l : ∀ a, Y a ≤ C a)
    (d : ∑ a, rk (C a) = rk (univ.sup C)) :
    V.Exact (univ.sup Y) (∑ a, χ a) ∧ rk (univ.sup Y) = ∑ a, rk (Y a) ∧ ∀ x, V.deg x (univ.sup Y) = ∑ a, V.deg x (Y a) := by
  obtain ⟨f, e⟩ := exists_total L ι σ
  have z : Lin.Sub.pi C ⊓ ker f = ⊥ := by simpa [e, d] using rk_exact f (.pi C)
  have i y (m : y ∈ Lin.Sub.pi C) (n : f.app y = 0) : y = 0 := z.le ⟨m, n⟩
  have r : rk (univ.sup Y) = rk (Lin.Sub.pi Y) := e Y ▸ rk_map_eq fun y m => i y (pi_mono l m)
  refine ⟨e Y ▸ (Exact.pi h).map f (Class.pi _ k) (pi_mono l) i, r.trans (rk_pi _), fun x => ?_⟩
  have b := (Exact.pi h).fin x
  have n := rat_of_coef (Class.pi _ k)
  rw [← deg_pi fun a => (h a).fin x, Vars.deg, r, ← e, PHom.map_map _ _ b.2.1,
    ht_map_of_injOn b.2.2 (c.C.neutral (Class.pi _ k).1) ((PHom.mono _ b.2.1 (moving_of_rational n) (pi_mono l)).trans (ev_rat n).le) z, Vars.deg]

theorem IsGas.copy (h : V.IsGas G) {g e} (k : V.Copy V' g e) : V'.IsGas (perm g G) ∧ ∀ x v, V'.euler (perm g G) x v = V.euler G (x ∘ e) (v ∘ e) := by
  classical
  obtain ⟨I, s, F, γ, p⟩ := h
  have r {i} (m : i ∈ s) := k.copy (p.mem m)
  have q : V'.Presents s (e ∘ F) γ (perm g G) := by
    refine ⟨by rw [k.axes, p.axes, image_image], fun i a j b n => p.inj a b (by_contra fun ne => (sites_nonempty (F j)).ne_empty ?_),
      fun i m => (k.w_eq (p.mem m)).trans (p.w i m), p.room, ?_⟩
    · simpa [g.injective.image_injective ((r a).sites.symm.trans ((congrArg _ n).trans (r b).sites))] using V.disjoint (p.mem a) (p.mem b) ne
    simp only [p.eq, k.amb, WeightedConfiguration.states, Hom.map_inf, Hom.map_finsetInf]
    exact congrArg (· ⊓ _) <| inf_congr rfl fun j b => inf_congr rfl fun i a => by
      simp [(r a).K (p.room.divisor i a j b).profile, (r b).Γ]
  exact ⟨⟨_, _, _, _, q⟩, fun x v => by rw [p.euler_eq, q.euler_eq]; exact congrArg _ (prod_congr rfl fun i m => (r m).width)⟩

namespace RegularDirectSum
variable (p : V.RegularDirectSum ι) (s : Finset p.σ)

theorem indep (a) : Indep (p.G a) (p.C a) := ⟨_, (p.gas a).on, (p.coef a).2⟩

theorem numbers : V.Exact (p.sum s) (∑ a ∈ s, rk (p.C a) • V.euler (p.G a)) ∧ rk (p.sum s) = ∑ a ∈ s, rk (p.C a) * rk (p.G a) ∧
    ∀ x, V.deg x (p.sum s) = ∑ a ∈ s, rk (p.C a) * V.deg x (p.G a) := by
  have h := Exact.direct (σ := s) (fun a => (p.gas a).exact.const_inf (p.coef a) (p.indep a)) (p.coef ·) (fun _ => inf_le_left)
    ((sum_coe_sort s _).trans ((direct_subset p.direct s).trans (congrArg _ (sup_attach s _).symm)))
  have d a x : V.deg x (p.C a ⊓ (p.G a).pow ι) = rk (p.C a) * V.deg x (p.G a) := by
    have f := (p.gas a).exact.fin x
    have t := Class.tens _ f (fin_of_coef (p.coef a))
    rw [← deg_tens_coef (p.coef a) f (p.indep a), show p.C a ⊓ (p.G a).pow ι = ((p.G a).tens (p.C a)).reindex (.punitProd ι) by ext; simp [and_comm],
      Vars.deg, PHom.map_reindex _ _ t.2.1, ht_reindex _ t.2.2, rk_reindex, Vars.deg]
  simp only [d, rk_inf_pow (p.indep _).symm] at h
  rw [sum, ← sup_attach]; simpa only [← sum_coe_sort s, univ_eq_attach] using h

theorem exact : V.Exact (p.sum s) (∑ a ∈ s, rk (p.C a) • V.euler (p.G a)) := (p.numbers s).1
theorem euler_eq : V.euler (p.sum s) = ∑ a ∈ s, rk (p.C a) • V.euler (p.G a) := (p.exact s).euler_eq
theorem rk_eq : rk (p.sum s) = ∑ a ∈ s, rk (p.C a) * rk (p.G a) := (p.numbers s).2.1
theorem deg_eq (x) : V.deg x (p.sum s) = ∑ a ∈ s, rk (p.C a) * V.deg x (p.G a) := (p.numbers s).2.2 x

abbrev copy {g e} (k : V.Copy V' g e) : V'.RegularDirectSum ι where
  σ := p.σ
  C a := perm g (p.C a)
  G a := perm g (p.G a)
  coef a := ⟨c.C.ample.perm g (p.coef a).1, by rw [k.sites, ← g.image_compl]; exact On.image (p.coef a).2 g⟩
  gas a := ((p.gas a).copy k).1
  direct := by simp only [← Hom.map_finsetSup, Emb.rk_eq, p.direct]

theorem sum_copy {g e} (k : V.Copy V' g e) : perm g (p.sum s) = (p.copy k).sum s := by simp [sum]

end RegularDirectSum

namespace Regular

theorem euler_sub_eq_sum_of_subquotient (swaps : c.C.HasSwaps) {C C' : σ → L.Sub ι} {G : σ → L.Sub Unit} (h : ∀ a, V.Coef (C a)) (h' : ∀ a, V.Coef (C' a)) (l : ∀ a, C a ≤ C' a)
    (g : ∀ a, V.IsGas (G a)) (direct : ∑ a, rk (C' a) = rk (univ.sup C'))
    (e : Y = univ.sup fun a => C a ⊓ (G a).pow ι) (e' : Y' = univ.sup fun a => C' a ⊓ (G a).pow ι) :
    V.Regular Y Y' ∧ rk Y' - rk Y = ∑ a, (rk (C' a) - rk (C a)) * rk (G a) ∧
      (∀ x, V.deg x Y' - V.deg x Y = ∑ a, (rk (C' a) - rk (C a)) * V.deg x (G a)) ∧
      V.euler Y' - V.euler Y = ∑ a, (rk (C' a) - rk (C a)) • V.euler (G a) := by
  let k : Galois.SubField L := ⟨c.C.toClass, c.C.ample.closed, c.C.ample.perm⟩
  have r : k.Rich := .of_hasSwaps (k := k) c.C.ample.packing swaps le_rfl
  choose B b o i using fun a => r.exists_isCompl_off (Nullstellensatz.Constants.le_baseConstantPart (k := k) (h a).1) V.countable (h a).2
  have s a : C a ⊔ B a ⊓ C' a = C' a := by rw [← sup_inf_assoc_of_le _ (l a), (i a).sup_eq_top, top_inf_eq]
  have n a : rk (B a ⊓ C' a) = rk (C' a) - rk (C a) := by
    have := rk_sup_add_inf (C a) (B a ⊓ C' a)
    simp [s, ← inf_assoc, (i a).inf_eq_bot] at this; linarith
  let p : V.RegularDirectSum ι := ⟨σ ⊕ σ, Sum.elim C fun a => B a ⊓ C' a, Sum.elim G G, Sum.rec h fun a => Class.inf _ ⟨b a, o a⟩ (h' a), Sum.rec g g, by
    rw [← univ_disjSum_univ, sup_disjSum, ← Finset.sup_sup]; simp [Pi.sup_def, s, n, direct]⟩
  have u : Y = p.sum (univ.disjSum ∅) := by simp [RegularDirectSum.sum, e, p, Function.comp_def]
  have u' : Y' = p.sum (univ.disjSum univ) := by
    rw [RegularDirectSum.sum, sup_disjSum, ← Finset.sup_sup, e']
    exact sup_congr rfl fun a _ => (congrArg (· ⊓ _) (s a)).symm.trans (sup_inf_pow (p.indep (.inl a)).symm (p.indep (.inr a)).symm)
  refine ⟨⟨p, _, _, subset_univ _, u, u'⟩, ?_⟩
  rw [u, u']; simp only [p.rk_eq, p.deg_eq, p.euler_eq]
  simp only [p, sum_disjSum]; simp [n]

section
variable (h : V.Regular Y Y')
include h

theorem le : Y ≤ Y' := by obtain ⟨p, s, t, l, rfl, rfl⟩ := h; exact sup_mono l
theorem left : V.Exact Y (V.euler Y) := by obtain ⟨p, s, t, l, rfl, rfl⟩ := h; exact (p.exact s).self
theorem right : V.Exact Y' (V.euler Y') := by obtain ⟨p, s, t, l, rfl, rfl⟩ := h; exact (p.exact t).self
theorem roch : V.Roch Y Y' (V.euler Y' - V.euler Y) := h.left.roch h.right h.le

theorem bot_left : V.Regular ⊥ Y := let ⟨p, s, _, _, e, _⟩ := h; ⟨p, ∅, s, empty_subset _, rfl, e⟩

theorem exists_sum : ∃ (σ : Type) (s : Finset σ) (r : σ → ℝ) (G : σ → L.Sub Unit), (∀ a, V.IsGas (G a)) ∧
    V.euler Y' - V.euler Y = ∑ a ∈ s, r a • V.euler (G a) := by
  classical
  obtain ⟨p, s, t, l, rfl, rfl⟩ := h
  exact ⟨_, t \ s, (rk <| p.C ·), _, p.gas, by rw [p.euler_eq, p.euler_eq, sum_sdiff_eq_sub l]⟩

protected theorem copy {g e} (k : V.Copy V' g e) : V'.Regular (perm g Y) (perm g Y') ∧
    ∀ x v, V'.euler (perm g Y) x v = V.euler Y (x ∘ e) (v ∘ e) ∧ V'.euler (perm g Y') x v = V.euler Y' (x ∘ e) (v ∘ e) := by
  obtain ⟨p, s, t, l, rfl, rfl⟩ := h
  exact ⟨⟨p.copy k, s, t, l, p.sum_copy s k, p.sum_copy t k⟩, by simp [p.sum_copy _ k, RegularDirectSum.euler_eq, ((p.gas _).copy k).2]⟩

theorem exists_off (n : A.Countable) (d : Disjoint A V.sites) (o : On Aᶜ Y) (o' : On Aᶜ Y') :
    ∃ (p : V.RegularDirectSum ι) (s t : Finset p.σ), (∀ a, On Aᶜ (p.C a)) ∧ s ⊆ t ∧ Y = p.sum s ∧ Y' = p.sum t := by
  obtain ⟨p, s, t, l, e, e'⟩ := h
  obtain ⟨S, i, m, o⟩ := On.exists_countable_family (X := fun b => bif b then Y' else Y) (Bool.rec o o')
  obtain ⟨T, m', k⟩ := exists_on_family p.C
  obtain ⟨g, f, j⟩ := GaussianFoundations.exists_copy (m.union V.countable) (m'.mono Set.sdiff_subset) n Set.disjoint_sdiff_right
  have q := copy_self (V := V) fun s m => f s (.inr m)
  refine ⟨p.copy q, s, t, fun a => On.compl (On.copy (On.mono (k a) le_sup_sdiff) f) ?_, l, ?_, ?_⟩
  · exact ((Set.subset_compl_iff_disjoint_left.1 i).union_right d).union_right j
  · rw [← p.sum_copy, ← e]; exact (On.fixed (On.inl (o false)) f).symm
  · rw [← p.sum_copy, ← e']; exact (On.fixed (On.inl (o true)) f).symm

theorem image {μ : Type} [Finite μ] {Φ : L.Sub μ} (q : V.Coef Φ) (i : Indep Y Φ) (i' : Indep Y' Φ) (T : L.Sub ι → L.Sub κ) (r : ℝ)
    (coef : ∀ X, V.Coef X → V.Coef (T X)) (rank : ∀ X, Indep X Φ → rk (T X) = rk X * r)
    (sup : ∀ X X', Indep X Φ → Indep X' Φ → T (X ⊔ X') = T X ⊔ T X') (inf : ∀ X (G : L.Sub Unit), Indep Φ G → T (X ⊓ G.pow ι) = T X ⊓ G.pow κ) :
    V.Regular (T Y) (T Y') := by
  obtain ⟨S, a, b⟩ := i
  obtain ⟨S', a', b'⟩ := i'
  obtain ⟨A, l, n, o⟩ := On.exists_countable (On.inter q.2 (On.inter b b'))
  obtain ⟨p, s, t, k, l, rfl, rfl⟩ := h.exists_off n (Set.disjoint_left.2 fun _ m => (l m).1) (On.mono a fun _ m k => (l k).2.1 m)
    (On.mono a' fun _ m k => (l k).2.2 m)
  have i a : Apart Φ (p.C a) := (On.indep_compl o (k a)).symm
  have j a : Apart Φ (p.G a) := ⟨_, (p.gas a).on, q.2⟩
  have e (s : Finset p.σ) {X : p.σ → L.Sub ι} (i : ∀ a, Apart Φ (X a)) : T (s.sup X) = s.sup fun a => T (X a) := by
    induction s using Finset.cons_induction with
    | empty => simpa using rank ⊥ .bot_left
    | cons a s _ h => rw [sup_cons, sup _ _ (i a) (Class.finsetSup (Apart Φ) fun a _ => i a), h, sup_cons]
  refine ⟨⟨p.σ, (T <| p.C ·), p.G, (coef _ <| p.coef ·), p.gas, ?_⟩, s, t, l, ?_⟩
  · rw [← e _ i, rank _ (Class.finsetSup (Apart Φ) fun a _ => i a), ← p.direct, sum_mul]; exact sum_congr rfl fun a _ => rank _ (i a)
  · simp only [RegularDirectSum.sum, e _ fun a => Class.inf _ (i a) (Class.pow _ (j a)), inf _ _ (Indep.symm (j _)), and_self]

protected theorem reindex (e : ι ≃ κ) : V.Regular (Y.reindex e) (Y'.reindex e) :=
  h.image (Φ := (⊤ : L.Sub ι)) (Class.top _) .top_right .top_right _ 1 (fun _ => Class.reindex _) (by simp) (by simp [reindex_sup]) (by simp [reindex_inf])

theorem inf_const (q : V.Coef Q) (i : Indep Y Q) (i' : Indep Y' Q) : V.Regular (Y ⊓ Q.pow ι) (Y' ⊓ Q.pow ι) :=
  h.image q i i' (· ⊓ Q.pow ι) _ (fun _ _ => by in_class) (fun _ => rk_inf_pow) (fun _ _ => sup_inf_pow) fun _ _ _ => inf_right_comm ..

protected theorem pack {Φ} (p : IsPacking Φ) (q : V.Coef Φ) (i : Indep Y Φ) (i' : Indep Y' Φ) : V.Regular (pack Φ Y) (pack Φ Y') :=
  have b {X : L.Sub ι} (i : Indep X Φ) := Indep.symm (Class.packBase (Apart X) i.symm)
  h.image q i i' _ _ (fun _ => Class.pack _ q) (fun _ i => p.packs.rk_pack (b i)) (fun _ _ i j => p.packs.pack_sup (b i) (b j)) fun _ _ i => p.packs.pack_inf_pow i _

end

protected theorem pow {Y Y' : L.Sub Unit} (h : V.Regular Y Y') :
    V.Regular (Y.pow ι) (Y'.pow ι) ∧ V.euler (Y'.pow ι) - V.euler (Y.pow ι) = (Nat.card ι : ℝ) • (V.euler Y' - V.euler Y) :=
  ⟨h.image (Φ := (⊤ : L.Sub ι)) (Class.top _) .top_right .top_right _ (Nat.card ι) (fun _ => Class.pow _) (by simp [mul_comm]) (by simp [Lin.Sub.pow_sup])
    (by simp [Lin.Sub.pow_inf]), by rw [h.left.pow.euler_eq, h.right.pow.euler_eq, smul_sub]⟩

protected theorem pi {Y Y' : σ → L.Sub ι} (h : ∀ a, V.Regular (Y a) (Y' a)) : V.Regular (.pi Y) (.pi Y') := by
  classical
  choose p s t l e e' using h
  let T a : SupBotHom (L.Sub ι) (L.Sub (σ × ι)) :=
    ⟨⟨fun X => .pi fun b => if b = a then X else ⊥, fun _ _ => by rw [← pi_sup]; congr 1; grind⟩, by simp⟩
  have k (s : ∀ a, Finset (p a).σ) (X : ∀ a, (p a).σ → L.Sub ι) : (Lin.Sub.pi fun a => (s a).sup (X a)) = (univ.sigma s).sup fun a => T a.1 (X a.1 a.2) := by
    rw [pi_eq_sup, sup_sigma]; exact sup_congr rfl fun a _ => map_finset_sup (T a) ..
  have i a X (G : L.Sub Unit) : T a (X ⊓ G.pow ι) = T a X ⊓ G.pow _ := by
    rw [← pow_right]; refine Eq.trans (congrArg Lin.Sub.pi (funext fun b => ?_)) (pi_inf _ _); split <;> simp
  refine ⟨⟨Σ a, (p a).σ, fun a => T a.1 ((p a.1).C a.2), fun a => (p a.1).G a.2, fun a => Class.pi _ fun b => ?_, fun a => (p a.1).gas a.2, ?_⟩,
    univ.sigma s, univ.sigma t, sigma_mono le_rfl l, by simp only [funext e, funext e', RegularDirectSum.sum, k, i, and_self]⟩
  · split; exacts [RegularDirectSum.coef .., Class.bot _]
  · rw [← univ_sigma_univ, ← k _ fun a => (p a).C, sum_sigma]; simp [T, apply_ite rk, RegularDirectSum.direct]

end Regular

theorem IsGas.regular (h : V.IsGas G) : V.Regular ⊥ (G.pow ι) :=
  ⟨⟨Unit, fun _ => ⊤, fun _ => G, fun _ => Class.top _, fun _ => h, by simp⟩, ∅, {()}, empty_subset _, rfl, by simp [RegularDirectSum.sum]⟩

end Vars
end GaussianFoundations.Points.Construction
