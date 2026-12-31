import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.RegularSequences
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.GeneralSections
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafSequenceProducts

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Flat Filter Topology Finset Function

noncomputable section

variable {Ω : Lin} [Tensor Ω]

def Within (V : Variety Ω) (R : ℕ → Set Site) (b : ℕ → Ω.Sub Unit) : Prop := ∀ n, V.const (b n) ∧ On (R n) (b n)

theorem Within.on {V : Variety Ω} {g : Copy V} {b} (h : Within V g.sites b) (n) : (cut g b n).SubquotientOn (g.sites n) :=
  ⟨g.on_source n, g.on_kernel n, Class.top _, (h n).2⟩

theorem Within.isMildOverVariety_pairs_cut {V : Variety Ω} {𝓕 : Family V} {g : Copy V} {b} (h : Within V g.sites b) (p : ∀ n, 0 < g.rank n) (m : 𝓕.Mild g.sys) :
    IsMildOverVariety 𝓕 (pairs (cut g b)) := ⟨fun n _ => Four.Over.congr (x := cut g b n) ⟨g.const n, g.field n, Class.top _, (h n).1, p n⟩, m⟩

variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {𝓕 : Family v.variety}
  {𝓛 : LeafFamily v} {J : ℕ} (φ : ℕ → Profile G)

def sect (B : LeafSequence 𝓕 𝓛) (s : ℕ → ℕ) (n : ℕ) : Ω.Map Unit Unit := ∑ j : Fin 𝓛.h, (s n : ℤ) ^ j.1 • (B.leaf n).op 0 j

def coker (B : LeafSequence 𝓕 𝓛) (s : ℕ → ℕ) : ℕ → Pair Ω := pairs (cut (B.copy φ 1) fun n => (sect B s n).image (B.frame 0 n).space)

section

variable {φ} (B : LeafSequence 𝓕 𝓛) (s : ℕ → ℕ) {n : ℕ}

theorem image_sect_le {X Y} (h : ∀ j, ((B.leaf n).op 0 j).image X ≤ Y) : (sect B s n).image X ≤ Y := Lin.Map.image_le_iff.2 fun x m => by
  simp only [Lin.Map.mem_preimage, sect, Lin.Map.sum_apply, Lin.Map.zsmul_apply]
  exact sum_mem fun j _ => zsmul_mem (h j (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)) _

theorem const_sect (n) : v.const.toClass.HasMap (sect B s n) := .sum fun j _ => .zsmul ((B.leaf n).isLocal 0 j).const _

theorem on_sect (n) : (On (B.sites n) : Class Ω).HasMap (sect B s n) := .sum fun j _ => .zsmul ((B.leaf n).on_op 0 j) _

theorem within_sect (φ) : Within v.variety (B.copy φ 1).sites fun n => (sect B s n).image (B.frame 0 n).space := fun n =>
  ⟨(const_sect B s n).image ((B.copy φ 0).const n), (on_sect B s n).image ((B.copy φ 0).on_source n)⟩

theorem isCut_coker (t : IsThin S φ) (z : 𝓕.Null (B.copy φ 0).sys) : IsCut 𝓕 (B.copy φ 1).sys (coker φ B s) :=
  isCut_of_image (f := sect B s) (e := cut (B.copy φ 1) _) ((within_sect B s φ).isMildOverVariety_pairs_cut (B.off 1 t fun _ => Set.disjoint_empty _).pos (B.mild 1 t))
    (B.copy φ 0) (within_sect B s φ).on z (fun n => congrFun ((B.rank_copy 0 t).trans (B.rank_copy 1 t).symm) n) (fun _ => rfl) (fun _ => rfl)
    ⟨const_sect B s, fun n => image_sect_le B s fun j => ((B.leaf n).isLocal 0 j).space, fun n => image_sect_le B s fun j => ((B.leaf n).isLocal 0 j).K _⟩
    (on_sect B s)

theorem fair_twist_copy_of_isThin (t : IsThin S φ) (k) : IsMildOverVariety 𝓕 (twist (B.copy φ k).sys) :=
  Within.isMildOverVariety_pairs_cut (g := B.copy φ k) (b := ⊥) (fun _ => ⟨Class.bot _, Class.bot _⟩) (B.off k t fun _ => Set.disjoint_empty _).pos (B.mild k t)

theorem null_copy_of_isBlock (t : IsThin S φ) (b : B.IsBlock) : 𝓕.Null (B.copy φ 0).sys := HasWidth.null (by simpa [b.start] using B.hasWidth 0) t

end

variable (B : Fin J → LeafSequence 𝓕 𝓛) (o : ℕ → Ops Ω 1 𝓛.h J) (σ : ℝ)

structure Shows (K : Finset (Fin J)) (E : ℕ → Pair Ω) (μ : ℕ → ℝ) (X : ℕ → Pieces Ω J) : Prop where
  coherent : Coherent o X μ (K.piecewise 0 1)
  grows : Grows 1 #K μ (K.piecewise 0 1) X
  top_le (n k c) : (X n).top (0, k) ≤ ((B c).frame (k c) n).space
  maps (n k c j) : (((B c).leaf n).op (k c) j).image ((X n).top (0, k)) ≤ (X n).top (0, k + Pi.single c 1)
  le {k : Fin J → ℕ} : (∀ c ∉ K, k c = 1) → length μ X (0, k) ≤ σ * mass 𝓕 (E * ∏ c ∈ K, twist ((B c).copy φ (k c)).sys)
  ge {k : Fin J → ℕ} {b : Fin J → ℕ → Ω.Sub Unit} {Z : ℕ → Ω.Sub Unit} {r : ℝ} : (∀ c ∉ K, k c = 1) → (∀ c, Within v.variety (B c).sites (b c)) →
    (∀ n, Z n ≤ (X n).top (0, k) ⊓ K.sup (b · n) ⊔ (X n).bot (0, k)) → Tendsto (fun n => exc ((X n).top (0, k)) (Z n) / μ n) (hyperfilter ℕ) (𝓝 r) →
      σ * mass 𝓕 (E * ∏ c ∈ K, pairs (cut ((B c).copy φ (k c)) (b c))) ≤ r

variable {φ B o σ} {K : Finset (Fin J)} {E : ℕ → Pair Ω} {μ : ℕ → ℝ} {X : ℕ → Pieces Ω J} {c : Fin J} {k : Fin J → ℕ}

theorem Shows.eq (h : Shows φ B o σ K E μ X) (e : ∀ c ∉ K, k c = 1) : length μ X (0, k) = σ * mass 𝓕 (E * ∏ c ∈ K, twist ((B c).copy φ (k c)).sys) :=
  (h.le e).antisymm (h.ge (b := ⊥) e (fun _ _ => ⟨Class.bot _, Class.bot _⟩) (fun _ => le_sup_right) (h.coherent.tendsto k zero_le_one))

variable [IsAddTorsionFree Ω.M]

theorem Shows.nonpos (h : Shows φ B o σ ∅ E μ X) (c : Fin J) : σ * mass 𝓕 E ≤ 0 := by
  have t := tiny_iff_le.2 (h.coherent.le_of_grows h.grows c zero_le_one (k := 1) (by simp))
  have e := h.eq (k := 1) (by simp)
  rw [prod_empty, mul_one] at e
  refine e ▸ le_of_forall_gt_imp_ge_of_dense fun ε p => le_of_tendsto (h.coherent.tendsto 1 zero_le_one) ?_
  filter_upwards [t ε p, h.coherent.pos] with n t p using (div_le_iff₀ p).2 (abs_of_pos p ▸ t)

variable (t : IsThin S φ) (block : ∀ c, (B c).IsBlock) (op : ∀ n c, (o n).leaf c = ((B c).leaf n).op) (pos : 0 < σ)

include t block op pos

theorem Shows.slow_cut (h : Shows φ B o σ (insert c K) E μ X) (off : c ∉ K) (f : IsMildOverVariety 𝓕 E) :
    ∀ᶠ s in slow (hyperfilter ℕ).1, loss 𝓕 ((B c).copy φ 1).sys (coker φ (B c) s) E = 0 ∧ ∃ Y, Shows φ B o σ K (E * coker φ (B c) s) μ Y := by
  have x := h.coherent
  have null (c) := null_copy_of_isBlock (B c) t (block c)
  have up : ((insert c K).piecewise 0 1 + Pi.single c 1 : Fin J → ℕ) = K.piecewise 0 1 := by ext i; by_cases e : i = c <;> simp [piecewise, e, off]
  filter_upwards [x.slow_injective c, x.slow_length c, x.slow_grows (card_insert_of_notMem off ▸ h.grows) c] with s inj len grows
  let Y (n) := (X n).cut c ((o n).comb c (s n))
  have y : Coherent o Y μ _ := up ▸ x.cut inj
  have light := isCut_coker (B c) s t (null c)
  have down {k : Fin J → ℕ} (e : ∀ c ∉ K, k c = 1) : update k c 0 + Pi.single c 1 = k := by ext i; by_cases q : i = c <;> simp [q, e c off]
  have ne {i} (m : i ∈ K) : i ≠ c := ne_of_mem_of_not_mem m off
  have ge {k : Fin J → ℕ} {b : Fin J → ℕ → Ω.Sub Unit} {Z : ℕ → Ω.Sub Unit} {r} (e : ∀ c ∉ K, k c = 1) (w : ∀ c, Within v.variety (B c).sites (b c))
      (l : ∀ n, Z n ≤ (X n).top (0, k) ⊓ K.sup (b · n) ⊔ (Y n).bot (0, k))
      (lim : Tendsto (fun n => exc ((X n).top (0, k)) (Z n) / μ n) (hyperfilter ℕ) (𝓝 r)) :
      σ * mass 𝓕 (E * coker φ (B c) s * ∏ c ∈ K, pairs (cut ((B c).copy φ (k c)) (b c))) ≤ r := by
    convert h.ge (b := update b c fun n => (sect (B c) s n).image ((B c).frame 0 n).space) (fun i m => e i (mt mem_insert_of_mem m))
      ((forall_update_iff b fun i => Within v.variety (B i).sites).2 ⟨within_sect _ s φ, fun i _ => w i⟩) (fun n => (l n).trans ?_) lim using 3
    · rw [prod_insert off, update_self, e c off, mul_assoc]
      exact congrArg (E * ·) (congrArg _ (prod_congr rfl fun i m => by rw [update_of_ne (ne m)]))
    have a := image_sect_le (B c) s fun j => by simpa only [update_self, down e] using h.maps n (update k c 0) c j
    have a' := Lin.Map.image_mono (f := sect (B c) s n) (h.top_le n (update k c 0) c)
    have q : (Y n).bot (0, k) = (sect (B c) s n).image ((X n).top (0, update k c 0)) ⊔ (X n).bot (0, k) := by
      simp [Y, Ops.comb, sect, op, e c off, Deg.down, tsub_eq_of_eq_add (down e).symm]
    rw [sup_insert, sup_congr (f := (update b c _ · n)) rfl fun i m => by rw [update_of_ne (ne m)], q, ← sup_assoc]
    rw [update_self] at a' ⊢
    exact sup_le_sup_right (sup_le (inf_le_inf_left _ le_sup_right) (le_inf a (le_sup_of_le_left a'))) _
  have le {k : Fin J → ℕ} (e : ∀ c ∉ K, k c = 1) : letI Q := E * ∏ c ∈ K, twist ((B c).copy φ (k c)).sys
      length μ Y (0, k) ≤ σ * (mass 𝓕 (Q * twist ((B c).copy φ 1).sys) - mass 𝓕 Q) := by
    have e' (i) (m : i ∉ insert c K) : update k c 0 i = 1 := by grind
    have := len 0 zero_le_one (update k c 0) fun i => by by_cases m : i ∈ insert c K <;> simp [-mem_insert, m, e']
    rw [down e, h.eq e', h.eq (k := k) (by grind), prod_insert off, prod_insert off, update_self, e c off,
      prod_congr rfl fun i m => by rw [update_of_ne (ne m)]] at this
    simp only [mul_comm (twist _), ← mul_assoc] at this
    rw [(f.mul_prod (fun i => fair_twist_copy_of_isThin (B i) t (k i)) K).mass_congr (null c).equivalent, _root_.map_one, mul_one] at this
    linarith
  have shows : Shows φ B o σ K (E * coker φ (B c) s) μ Y := ⟨y, up ▸ grows, h.top_le, h.maps, fun {k} e => (le e).trans <| by
    have := light.nonneg (f.mul_prod (fun i => fair_twist_copy_of_isThin (B i) t (k i)) K)
    rw [loss, mul_right_comm] at this; gcongr; linarith, ge⟩
  refine ⟨(light.nonneg f).antisymm' ?_, Y, shows⟩
  have e (i) (m : i ∉ K) : K.piecewise (0 : Fin J → ℕ) 1 i = 1 := by simp [m]
  have := le_of_mul_le_mul_left ((shows.eq e).symm.trans_le (le e)) pos
  have drop {Q} (q : IsMildOverVariety 𝓕 Q) : mass 𝓕 (Q * ∏ c ∈ K, twist ((B c).copy φ (K.piecewise (0 : Fin J → ℕ) 1 c)).sys) = mass 𝓕 Q := by
    rw [← _root_.map_prod, q.mass_congr (Family.Null.prod fun i m => by rw [K.piecewise_eq_of_mem _ _ m]; exact null i).equivalent, _root_.map_one, mul_one]
  rw [drop (f.mul light.fair), mul_right_comm, drop (f.mul (fair_twist_copy_of_isThin _ t 1)), drop f] at this
  unfold loss; linarith

theorem isList_of_shows [NeZero J] {L L' : ℕ → Sys Ω} {Q U} (i : 𝓕.Inverse L L') (q : IsMildOverVariety 𝓕 Q) (succ : ∀ p ∈ U, p + 1 ∈ U)
    (w : ∀ c, 𝓕.Equivalent ((B c).copy φ 1).sys (L * L')) (h : ∀ p ∈ U, ∃ μ X, Shows φ B o σ univ (twisted L L' Q p) μ X) :
    IsList 𝓕 L L' Q U (fun c => ((B c).copy φ 1).sys) ∧ ∀ p ∈ U, (fwdDiff 1)^[J] (fun p => mass 𝓕 (twisted L L' Q p)) p ≤ 0 := by
  have light (c s) := isCut_coker (B c) s t (null_copy_of_isBlock _ t (block c))
  let E (s : Fin J → ℕ → ℕ) (I : Finset (Fin J)) (p) := twisted L L' Q p * ∏ c ∈ I, coker φ (B c) (s c)
  have fair (s I p) : IsMildOverVariety 𝓕 (E s I p) := (q.mul (fair_twist_of_mild (fun n => ((i.left n).pow _).mul ((i.right n).pow _))
    ((i.mild.pow _).mul (i.symm.mild.pow _)))).mul_prod (fun c => (light c _).fair) I
  have ins {s I p c} (n : c ∉ I) : E s (insert c I) p = E s I p * coker φ (B c) (s c) := by simp only [E, prod_insert n]; ac_rfl
  have loss_eq {s I p c} (n : c ∉ I) : loss 𝓕 ((B c).copy φ 1).sys (coker φ (B c) (s c)) (E s I p) =
      mass 𝓕 (E s (insert c I) p) - (mass 𝓕 (E s I (p + 1)) - mass 𝓕 (E s I p)) := by
    rw [loss, ins n, (fair ..).mass_congr (w c), sub_add]
    congr 3; simp only [E, twisted, Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one, pow_succ, _root_.map_mul]; ac_rfl
  have key (C : Finset (Fin J)) : ∃ s, ∀ I ⊆ C, ∀ p ∈ U,
      mass 𝓕 (E s I p) = (fwdDiff 1)^[#I] (fun p => mass 𝓕 (twisted L L' Q p)) p ∧ ∃ μ X, Shows φ B o σ Iᶜ (E s I p) μ X := by
    induction C using Finset.induction with
    | empty => exact ⟨0, fun I s p m => by simpa [subset_empty.1 s, E] using h p m⟩
    | insert c C off ih =>
      obtain ⟨s, ih⟩ := ih
      choose eq μ X x using ih
      obtain ⟨r, k⟩ := (eventually_countable_forall.2 fun I => eventually_countable_forall.2 fun l : I ⊆ C => eventually_countable_forall.2 fun p =>
        eventually_countable_forall.2 fun m => Shows.slow_cut t block op pos (c := c) (K := (insert c I)ᶜ)
          ((insert_compl_insert (mt (@l c) off)).symm ▸ x I l p m) (by simp) (fair ..)).exists
      have old {I} (l : I ⊆ C) (p) : E (update s c r) I p = E s I p :=
        congrArg (_ * ·) (prod_congr rfl fun i m => by rw [update_of_ne (ne_of_mem_of_not_mem (l m) off)])
      refine ⟨update s c r, fun I sub p m => ?_⟩
      obtain l | ⟨I, l, rfl⟩ : I ⊆ C ∨ ∃ K ⊆ C, insert c K = I := by simpa [powerset_insert] using (powerset_insert C c).le (mem_powerset.2 sub)
      · rw [old l]; exact ⟨eq I l p m, _, _, x I l p m⟩
      have n := mt (@l c) off
      have e := loss_eq (s := update s c r) (p := p) n
      rw [update_self, old l, old l, (k I l p m).1, eq I l p m, eq I l _ (succ p m), eq_comm, sub_eq_zero] at e
      exact ⟨by rwa [card_insert_of_notMem n, iterate_succ_apply'], _, by rw [ins n, old l, update_self]; exact (k I l p m).2⟩
  obtain ⟨s, k⟩ := key univ
  replace k (I p) := k I (subset_univ _) p
  refine ⟨fun _ ε e => ⟨_, fun c => light c (s c), fun p _ m I c n => (loss_eq n).trans_le ?_⟩, fun p m => ?_⟩
  · rw [(k _ p m).1, (k _ p m).1, (k _ _ (succ p m)).1, card_insert_of_notMem n, iterate_succ_apply']
    exact (sub_self _).trans_le e.le
  · obtain ⟨e, μ, X, x⟩ := k univ p m
    rw [compl_univ] at x
    simpa [e] using nonpos_of_mul_nonpos_right (x.nonpos 0) pos

end

end SteinbergRankThree.Picard.Modules.Count
