import Gln.GaussianModel.SteinbergRankThree.Surface.Copies

noncomputable section

namespace SteinbergRankThree.Frame
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying SteinbergRankThree.Copying Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {T U R : Frame Ω G P} {N X Y Z : Ω.Sub Unit}

structure Iso (T U : Frame Ω G P) where
  app : Ω.Sub Unit → Ω.Sub Unit
  (sites new : Set Site)
  countable : sites.Countable
  left : T.sites ⊆ sites
  right : U.sites ⊆ sites
  subset : new ⊆ sites
  disjoint : Disjoint T.sites new
  continuous : Continuous app
  on_app {S : Set Site} {X : Ω.Sub Unit} : On S X → On (sites ∪ S) (app X)
  app_inf (X Y : Ω.Sub Unit) : app (X ⊓ Y) = app X ⊓ app Y
  rk_app {X : Ω.Sub Unit} : On newᶜ X → X ≤ T.space → rk (app X) = U.unit / T.unit * rk X
  app_off {Y : Ω.Sub Unit} : On sitesᶜ Y → app Y = Y ⊓ U.space
  app_K (x ψ) : app (T.K x ψ) = U.K x ψ
  app_space : app T.space = U.space

namespace Iso

variable (f : T.Iso U)

@[simps!] def translate (u : G) : (T.translate u).Iso (U.translate u) := { f with app_K _ _ := f.app_K .. }

theorem on_inv {S : Set Site} {g : Equiv.Perm Site} (x : On (g '' S)ᶜ X) : On Sᶜ (perm g⁻¹ X) := by
  simpa [← Set.image_compl_eq g.bijective, Set.image_image] using On.image x g⁻¹

@[simps] def move (g : Equiv.Perm Site) : (T.move g).Iso (U.move g) where
  app X := perm g (f.app (perm g⁻¹ X))
  sites := g '' f.sites
  new := g '' f.new
  countable := f.countable.image g
  left := Set.image_mono f.left
  right := Set.image_mono f.right
  subset := Set.image_mono f.subset
  disjoint := (Set.disjoint_image_iff g.injective).2 f.disjoint
  continuous := by have := f.continuous; fun_prop
  on_app x := by simpa [Set.image_union, Set.image_image] using On.image (f.on_app (On.image x g⁻¹)) g
  app_inf := by simp [f.app_inf]
  rk_app x l := by simpa using f.rk_app (on_inv x) (by simpa using (perm g⁻¹).mono l)
  app_off y := by simp [f.app_off (on_inv y)]
  app_K := by simp [f.app_K]
  app_space := by simp [f.app_space]

theorem mono (l : X ≤ Y) : f.app X ≤ f.app Y := inf_eq_left.1 (by rw [← f.app_inf, inf_eq_left.2 l])

theorem off_new (y : On f.sitesᶜ Y) : On f.newᶜ Y := On.mono y (Set.compl_subset_compl.2 f.subset)

theorem app_sup (x : On f.newᶜ X) (y : On f.newᶜ Y) (a : X ≤ T.space) (b : Y ≤ T.space) : f.app (X ⊔ Y) = f.app X ⊔ f.app Y := by
  refine (eq_of_le_of_rk_le (sup_le (f.mono le_sup_left) (f.mono le_sup_right)) ?_).symm
  have e := rk_sup_add_inf (f.app X) (f.app Y)
  rw [← f.app_inf, f.rk_app (Class.inf _ x y) (inf_le_of_left_le a), f.rk_app x a, f.rk_app y b, ← mul_add, ← rk_sup_add_inf] at e
  rw [f.rk_app (Class.sup _ x y) (sup_le a b)]; linarith

theorem excess_app (x : On f.newᶜ X) (y : On f.newᶜ Y) (l : X ≤ T.space) : exc (f.app X) (f.app Y) = U.unit / T.unit * exc X Y := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← f.app_inf, f.rk_app x l, f.rk_app (Class.inf _ x y) (inf_le_of_left_le l), mul_sub]

variable [Complete Ω]

theorem app_iInf {β : Sort*} {X Y : β → Ω.Sub Unit} (h : ∀ a, f.app (X a) = Y a ⊓ U.space) : f.app (⨅ a, X a) = (⨅ a, Y a) ⊓ U.space := by
  rw [← iInf_plift_down, ← iInf_plift_down Y]
  refine tendsto_nhds_unique ((f.continuous.tendsto _).comp (tendsto_finsetInf _))
    ((((by fun_prop : Continuous (· ⊓ U.space)).tendsto _).comp (tendsto_finsetInf _)).congr fun s => ?_)
  induction s using Finset.cons_induction with
  | empty => exact (f.app_off (Class.top _)).symm
  | cons a s _ k => simp only [Function.comp_apply, Finset.inf_cons, f.app_inf, h] at k ⊢; rw [← k, inf_inf_distrib_right]

theorem app_D (d : Disjoint R.sites f.sites) (ψ) : f.app (R.D T ψ) = R.D U ψ := by
  have o {X : Ω.Sub Unit} (x : On R.sites X) := On.compl x d.symm
  have t {X : Ω.Sub Unit} (x : On T.sites X) := On.compl x f.disjoint.symm
  have box (x A B) : f.app (R.box T x A B) = R.box U x A B ⊓ U.space := by
    rw [Frame.box, f.app_sup (Class.inf _ (f.off_new (o (R.on_K ..))) (t T.on_space)) (Class.inf _ (f.off_new (o R.on_space)) (t (T.on_K ..)))
      inf_le_right (inf_le_of_right_le (T.K_le ..)), f.app_inf, f.app_inf, f.app_off (o (R.on_K ..)), f.app_off (o R.on_space), f.app_space, f.app_K,
      inf_right_idem, inf_assoc, inf_eq_right.2 (U.K_le ..)]
    exact (inf_eq_left.2 (sup_le inf_le_right (inf_le_of_right_le (U.K_le ..)))).symm
  rw [D, f.app_inf, f.app_inf, f.app_off (o R.on_space), f.app_space,
    f.app_iInf fun x => f.app_iInf fun A => f.app_iInf fun B => f.app_iInf fun _ => box x A B, D]
  ac_rfl

theorem exc_app_inf (d : Disjoint R.sites f.sites) (ψ) (n : On f.newᶜ N) (l : N ≤ T.space) (y : On f.sitesᶜ Y) (z : On f.sitesᶜ Z) :
    exc (f.app N ⊓ Y) (R.D U ψ ⊔ Z) = U.unit / T.unit * exc (N ⊓ Y) (R.D T ψ ⊔ Z) := by
  have a : On f.newᶜ (R.D T ψ) := On.compl (on_D ..) ((d.mono_right f.subset).union_left f.disjoint).symm
  have b : On f.newᶜ (Z ⊓ T.space) := Class.inf _ (f.off_new z) (On.compl T.on_space f.disjoint.symm)
  have l' : f.app N ≤ U.space := f.app_space ▸ f.mono l
  have cut {N : Ω.Sub Unit} {T : Frame Ω G P} (l : N ≤ T.space) : exc (N ⊓ Y) (R.D T ψ ⊔ Z ⊓ T.space) = exc (N ⊓ Y) (R.D T ψ ⊔ Z) := by
    rw [← sup_inf_assoc_of_le _ (D_le_right ..), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (inf_le_of_left_le l))]
  rw [← cut l, ← cut l', ← f.excess_app (Class.inf _ n (f.off_new y)) (Class.sup _ a b) (inf_le_of_left_le l), f.app_sup a b (D_le_right ..) inf_le_right,
    f.app_D d, f.app_inf, f.app_inf, f.app_off y, f.app_off z, f.app_space, inf_right_idem, ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le l')]

theorem excess_sup_eq_prod_unit_ratio_mul {ι : Type} {T U : ι → Frame Ω G P} (f : ∀ i, (T i).Iso (U i)) {S : ι → Set Site} {N : ι → Ω.Sub Unit} (α : ι → Profile G)
    (sub : ∀ i, (f i).sites ⊆ S i) (root : ∀ i, Disjoint R.sites (S i)) (leaves : Pairwise fun i j => Disjoint (S i) (S j))
    (o : ∀ i, On (S i) (N i)) (n : ∀ i, On (f i).newᶜ (N i)) (l : ∀ i, N i ≤ (T i).space) (s : Finset ι) (y : ∀ i ∈ s, On (S i)ᶜ Y ∧ On (S i)ᶜ Z) :
    exc (s.inf (fun i => (f i).app (N i)) ⊓ Y) (s.sup (fun i => R.D (U i) (α i)) ⊔ Z) =
      (∏ i ∈ s, (U i).unit / (T i).unit) * exc (s.inf N ⊓ Y) (s.sup (fun i => R.D (T i) (α i)) ⊔ Z) := by
  induction s using Finset.cons_induction generalizing Y Z with
  | empty => simp
  | cons a s m h =>
    rw [Finset.forall_mem_cons] at y
    have off {X : Ω.Sub Unit} (x : On (S a)ᶜ X) := On.mono x (Set.compl_subset_compl.2 (sub a))
    have ne {i} (k : i ∈ s) : Disjoint (S i) (S a) := leaves fun e => m (e ▸ k)
    have D {i j} {L : Frame Ω G P} (l : L.sites ⊆ (f i).sites) (d : Disjoint (S i) (S j)) : On (S j)ᶜ (R.D L (α i)) :=
      On.compl (on_D ..) ((root j).union_left (d.mono_left (l.trans (sub i)))).symm
    simp only [Finset.inf_cons, Finset.sup_cons, Finset.prod_cons, inf_assoc, sup_assoc, mul_assoc]
    rw [(f a).exc_app_inf ((root a).mono_right (sub a)) _ (n a) (l a), inf_left_comm, sup_left_comm, h, inf_left_comm, sup_left_comm]
    · exact fun i k => ⟨Class.inf _ (On.compl (o a) (ne k)) (y.2 i k).1, Class.sup _ (D (f a).left (ne k).symm) (y.2 i k).2⟩
    · exact off (Class.inf _ (Finset.inf_induction (p := (On (S a)ᶜ ·)) (Class.top _) (fun _ x _ => Class.inf _ x) fun i k =>
        On.compl ((f i).on_app (o i)) ((ne k).mono_left (Set.union_subset (sub i) le_rfl)).symm) y.1.1)
    · exact off (Class.sup _ (Finset.sup_induction (p := (On (S a)ᶜ ·)) (Class.bot _) (fun _ x _ => Class.sup _ x) fun i k => D (f i).right (ne k)) y.1.2)

variable [IsRich Ω] {S B : Set Site}

theorem exists_of_rel {Q Q' : Ω.Sub Unit} {Δ} (s : S.Countable) (b : B.Countable) (d : Disjoint S B) (t : T.sites ⊆ S) (u : U.sites ⊆ S)
    (q : On B Q) (q' : On B Q') (n : 0 < rk Q') (w : U.width = T.width) (v : T.unit * rk Q = U.unit * rk Q')
    (h : ∀ k, relImage Δ (T.term k ⊓ Q) = U.term k ⊓ Q') : ∃ f : T.Iso U, Disjoint S f.new := by
  obtain ⟨Θ, -, i, near⟩ := Copying.exists_iso (Δ := Δ) (M := T.space ⊓ Q) (M' := U.space ⊓ Q') rich_top trivial trivial trivial <| by
    rw [(On.indep U.on_space q' (d.mono_left u)).rk_inf, (On.indep T.on_space q (d.mono_left t)).rk_inf, rk_space, rk_space, w]
    linear_combination -T.width ^ 2 * v
  have le (X) : Θ.relImage X ≤ U.space ⊓ Q' := by simpa only [carry_unit, Lin.Sub.pow_unit] using carry_le i (X := X)
  have image (k) : Θ.relImage (T.term k) = U.term k ⊓ Q' := by
    have e := near _ (inf_le_inf_right Q (T.term_le k))
    have z := h .zero; have a := h .space
    simp only [term_zero, bot_inf_eq, term_space] at z a
    simp only [a, z, h, excess_self₃, rk_bot, mul_zero, add_zero, dist_le_zero] at e
    rw [← e, ← inf_eq_left.2 (le _), ← i.relImage_source, ← i.relImage_inf bot_le, ← inf_assoc, inf_eq_left.2 (T.term_le k)]
  obtain ⟨C, c, θ⟩ := Site.exists_large (eventually_on Θ)
  obtain ⟨e, new⟩ := exists_cancel (E' := ⊥) (bot_lt_iff_ne_bot.2 fun z => by simp [z] at n) b (Class.bot _) q' (s.union c)
  rw [Set.disjoint_union_right] at new
  have down {X : Ω.Sub Unit} (x : On (B ∪ e.new)ᶜ X) : e.down (X ⊓ Q') = X := by
    simpa only [Lin.Sub.pow_unit, e.down_off x] using e.down_inf_source X
  have apart : Disjoint S (B ∪ e.new) := d.union_right new.1.symm
  have term (k) : e.down (Θ.relImage (T.term k)) = U.term k := by rw [image, down (On.compl (U.on_term k) (apart.mono_left u).symm)]
  refine ⟨⟨fun X => e.down (Θ.relImage X), S ∪ C ∪ (B ∪ e.new), B ∪ e.new, (s.union c).union (b.union e.countable), by grind, by grind, by grind,
    apart.mono_left t, e.continuous_down.comp (by unfold relImage; fun_prop), fun {R X} x => ?_, fun X Y => ?_, fun {X} x l => ?_, fun {Y} y => ?_,
    fun x ψ => term (.K x ψ), term .space⟩, apart⟩
  · exact On.mono (e.on_down (T := C ∪ R) (Class.relImage _ (On.inl θ) (On.inr x))) (by grind)
  · rw [i.relImage_inf bot_le, e.down_inf (by simp)]
  · rw [e.rk_down_of_le (Class.relImage _ (On.compl θ new.2) (On.mono x (by grind))) (by simp) (by simpa using (le X).trans inf_le_right),
      i.rk_relImage, ← inf_assoc, inf_eq_left.2 l]
    have := T.unit_pos
    simp only [excess_eq_rank_sub_rank_inf₂, inf_bot_eq, rk_bot, (On.indep x q (by grind)).rk_inf, sub_zero, mul_zero, add_zero]
    field_simp; linear_combination rk X * v
  · rw [← carry_unit, carry_indep i (On.indep θ y (by grind)), Lin.Sub.pow_unit, ← inf_assoc,
      down (Class.inf _ (On.mono y (by grind)) (On.compl U.on_space (apart.mono_left u).symm))]

end Iso

variable (G P) in
def allKeys : Ultrafilter (Finset (Key G P) × ℕ) := open Classical in .of (atTop ×ˢ atTop)

theorem allKeys_le : (allKeys G P : Filter (Finset (Key G P) × ℕ)) ≤ atTop ×ˢ atTop := open Classical in Ultrafilter.of_le _

instance : Unbounded (allKeys G P : Filter (Finset (Key G P) × ℕ)) := ⟨⟨Prod.snd, tendsto_snd.mono_left allKeys_le⟩⟩

theorem IsCopy.exists_exact [Complete Ω] [IsRich Ω] (h : T.IsCopy U) {S : Set Site} (c : S.Countable) :
    ∃ f : (T.map (udiag (allKeys G P) Ω)).Iso (U.map (udiag _ Ω)), Disjoint S f.new := by
  have s := (T.countable.union U.countable).union c
  obtain ⟨A, a, n, d⟩ := exists_infinite s
  choose Q Q' Δ q q' θ v big near using fun i : Finset (Key G P) × ℕ =>
    h.exists_large s (by grind) (by grind) n d i.1 (Nat.one_div_pos_of_nat (n := i.2))
  have := HasLim.of_on a q; have := HasLim.of_on a q'; have := HasLim.of_on (s.union a) θ
  have r := tendsto_rk_ultralimit (allKeys G P) Q; have r' := tendsto_rk_ultralimit (allKeys G P) Q'
  have v := tendsto_nhds_unique ((r.const_mul T.unit).congr v) (r'.const_mul U.unit)
  have big := ge_of_tendsto' (r.add r') big
  refine (Iso.exists_of_rel (T := T.map (udiag (allKeys G P) Ω)) (U := U.map (udiag _ Ω)) (Δ := ulim _ Δ) s a d
    (by exact fun _ m => .inl (.inl m)) (by exact fun _ m => .inl (.inr m)) (on_ultralimit (.of_forall q))
    (on_ultralimit (.of_forall q')) ?_ h.width v fun k => ?_).imp fun _ => Disjoint.mono_left Set.subset_union_right
  · by_contra! l; nlinarith [T.unit_pos, U.unit_pos]
  obtain ⟨_, x⟩ := ultralimit_natural₂ (allKeys G P) Δ (fun i => T.term k ⊓ Q i) relImage (by simp)
  have e := le_of_tendsto_of_tendsto (tendsto_dist_ultralimit (allKeys G P) (fun i => (Δ i).relImage (T.term k ⊓ Q i)) fun i => U.term k ⊓ Q' i)
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left allKeys_le)).mul r)
    (((tendsto_fst.mono_left allKeys_le).eventually_ge_atTop {k}).mono fun i l => near i k (l (Finset.mem_singleton_self k)))
  rw [x] at e
  simpa using e

end SteinbergRankThree.Frame
