import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.ExplicitKernels
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Blocks
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Dilation
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.GenericNumbers

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Polynomial Orbits Finset
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} [PolyClosed R] {α : Type} {a b : τ → Qbar}

variable (R) in
def Differ (a b : τ → Qbar) : Prop := ∃ d ∈ integralFunctions₂ R, ∀ᶠ i in τ.𝒰, d i * (a i - b i) = 1

theorem Differ.symm : Differ R a b → Differ R b a := fun ⟨d, m, h⟩ => ⟨-d, neg_mem m, h.mono fun _ h => by rw [← h, Pi.neg_apply]; ring⟩

theorem exists_lagrange [Fintype α] [DecidableEq α] {a : α → τ → Qbar} (h : ∀ k, a k ∈ integralFunctions₂ R) (d : Pairwise fun j k => Differ R (a j) (a k)) {n} (s : Short n) :
    ∃ e : α → τ → Qbar[X], (∀ k, IsPoly R (e k)) ∧ ∀ᶠ i in τ.𝒰, (a · i).Injective ∧ ∀ j k, AdjoinRoot.mk ((X - C (a j i)) ^ n i) (e k i) = if j = k then 1 else 0 := by
  have c (j k) (ne : j ≠ k) : ∃ u, IsPoly R u ∧ ∀ᶠ i in τ.𝒰, a j i ≠ a k i ∧
      AdjoinRoot.mk ((X - C (a j i)) ^ n i) (u i) = 0 ∧ AdjoinRoot.mk ((X - C (a k i)) ^ n i) (u i) = 1 := by
    obtain ⟨c, m, r⟩ := d ne
    have p {c} (m : c ∈ integralFunctions₂ R) (k) : (fun i => C (c i) * (X - C (a k i))) ∈ powerSeqs R :=
      (powerSeqs R).mul_mem m ((powerSeqs R).sub_mem X_mem_powerSeqs (h k))
    obtain ⟨u, v, x, -, e⟩ := exists_add_pow_seq (p (neg_mem m) j) (p m k) s s
    refine ⟨_, x.mul (p (neg_mem m) j s), r.mono fun i r => ⟨fun z => by simp [z] at r, AdjoinRoot.mk_eq_zero.2 (.mul_left (pow_dvd_pow_of_dvd (dvd_mul_left ..) _) _), ?_⟩⟩
    rw [eq_sub_of_add_eq (e i), show C ((-c) i) * (X - C (a j i)) + C (c i) * (X - C (a k i)) = 1 by rw [← C_1, ← r]; simp; ring]
    simp [mul_pow, -map_pow]
  choose! u p r using c
  simp only [← eventually_imp_distrib_left, ← Filter.eventually_all] at r
  refine ⟨fun k i => ∏ j ∈ univ.erase k, u j k i, fun k => .prod fun j m => p j k (ne_of_mem_erase m), r.mono fun i r =>
    ⟨fun j k => not_imp_not.1 fun n => (r j k n).1, fun j k => ?_⟩⟩
  rw [map_prod]; split_ifs with e
  exacts [e ▸ prod_eq_one fun l m => (r l j (ne_of_mem_erase m)).2.2, prod_eq_zero (by simpa) (r j k e).2.1]

def ofIdempotents {L : Lin} [Ranked L] [Fintype α] {π : α → L.Map Unit Unit} (h : CompleteOrthogonalIdempotents π) : Partition L α :=
  have s (x) : ∑ k, π k x = x := by simpa using congrArg (· x) h.complete
  ⟨fun k => (π k).range, top_unique fun x _ => s x ▸ sum_mem fun k m => le_sup (f := fun k => (π k).range) m (by simp), by
    classical
    have e (j k x) := congrArg (· x) (h.mul_eq j k)
    simp only [Lin.Map.mul_apply, DFunLike.ite_apply, Lin.Map.zero_apply] at e
    have : (Lin.Map.tuple π).range = .pi fun k => (π k).range := le_antisymm (Lin.Map.image_le_iff.2 fun x _ => by simp) fun x m => by
      simp only [Lin.Sub.mem_pi, Lin.Map.mem_image] at m; choose y _ m using m
      exact Lin.Map.mem_image.2 ⟨∑ k, π k (y k), trivial, by simp only [Lin.Map.tuple_apply, map_sum (π _), e, sum_ite_eq]; simp [m]⟩
    rw [← rk_pi, ← this, Lin.Map.rk_image_eq _ _ fun x y e => by
      rw [← s x, ← s y]; exact sum_congr rfl fun k _ => funext fun u => congrFun e (k, u)]; simp⟩

theorem each_of_mem {L : Lin} {κ : Type} [Finite κ] {f : L.Map Unit Unit} (h : IsIdempotentElem f) {x} (m : x ∈ f.range.pow κ) : each κ f x = x :=
  funext fun j => by
    obtain ⟨y, -, q⟩ := Lin.Map.mem_image.1 (Lin.Sub.mem_pow.1 m j)
    simpa [q, each_apply] using congrFun (DFunLike.congr_fun h y) ()

theorem value_range {L L' : Lin} [Ranked L] [Ranked L'] {x : Spec L L'} {f : L.Map Unit Unit} {g} (v : HasValue x f g) (h : IsIdempotentElem f) : x f.range = g.range :=
  (eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 (v.mem (X := ⊤) (by simp) (by simp)))
    ((x.rk_eq _).trans (v.rk_eq (DFunLike.congr_fun h)).symm).le).symm

variable [Q.Linear] {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} (J : Joint Q' 𝒜)

namespace Joint

theorem off_kernelAt {κ : Type} [Finite κ] (h : a ∈ integralFunctions₂ R) (ε) : On J.long.sitesᶜ (kernelAt κ 𝒜.toActs a ε) :=
  On.compl (on_kernelAt 𝒜 h ε) J.disjoint.symm

theorem exists_partition [Fintype α] {a : α → τ → Qbar} (h : ∀ k, a k ∈ integralFunctions₂ R) (d : Pairwise fun j k => Differ R (a j) (a k)) {δ t : ℝ} (z : 0 ≤ δ)
    (eq : Fintype.card α * δ = t) (p : 0 < t) : ∃ (P : Partition K α) (P' : Partition K.Res α), (∀ k, ValuedField.red (P k) = P' k) ∧ P.In (On J.long.sites) ∧
      ∀ (κ : Type) [Finite κ] {b ε}, b ∈ integralFunctions₂ R → 0 ≤ ε → Nat.card κ < t → dist (P.mix fun k => kernelAt κ 𝒜.toActs (b * a k) ε)
        ((shear κ J.both.toActs).preimage (kernelAt κ 𝒜.toActs b ε)) ≤ 2 * (δ + Nat.card κ * (Nat.card κ / t)) := by
  classical
  have m : IsMonic R Q (fun i => ∏ k, (X - C (a k i)) ^ Q.len δ i) t := by simpa [z, eq] using IsMonic.prod (s := univ) fun k _ => isMonic_at (Q := Q) (h k) δ
  obtain ⟨e, o, r⟩ := exists_lagrange h d (Q.short_len δ)
  have dvd {i g} (j : (a · i).Injective) (h : ∀ k, AdjoinRoot.mk ((X - C (a k i)) ^ Q.len δ i) g = 0) : ∏ k, (X - C (a k i)) ^ Q.len δ i ∣ g :=
    Fintype.prod_dvd_of_coprime (fun _ _ n => (pairwise_coprime_X_sub_C j n).pow) fun k => AdjoinRoot.mk_eq_zero.1 (h k)
  have c {L : Lin} [Ranked L] (ℬ : Acts Q' R L) : CompleteOrthogonalIdempotents fun k => onBlocks ℬ m (e k) := by
    refine CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun j k n => ?_, ?_⟩
    · refine (onBlocks_mul m (o j) (o k)).trans <| (onBlocks_congr (g' := 0) m ((o j).mul (o k)) ?_).trans (by simp [onBlocks])
      exact r.mono fun i r => dvd r.1 (by simp [r.2, n.symm])
    · rw [onBlocks_sum m o, ← onBlocks_one (ℬ := ℬ) m J.joint.ratio p]
      exact (onBlocks_congr m .one (r.mono fun i r => dvd r.1 (by simp [r.2]))).symm
  have on : (ofIdempotents (c J.long.toActs)).In (On J.long.sites) := fun k => (J.long.on_op _ _ (entries_mulMod m (o k))).image (Class.top _)
  refine ⟨_, ofIdempotents (c J.long.res), fun k => ?_, on, fun κ _ b ε i y l => ?_⟩
  · exact value_range (x := ValuedField.red.toSpec) (J.long.red_op _ _ (entries_mulMod m (o k))) ((c J.long.toActs).idem k)
  set P := ofIdempotents (c J.long.toActs)
  have f (ε k) := on.off (J.off_kernelAt (κ := κ) (mul_mem i (h k)) ε)
  have A : (P.mix fun k => kernelAt κ 𝒜.toActs (b * a k) (ε + δ)) ≤ (blockShear κ J.both.toActs m).preimage (kernelAt κ 𝒜.toActs b ε) := by
    refine P.mix_le_iff'.2 fun k x ⟨u, v⟩ => ?_
    have := rem_blockShear (κ := κ) m J.joint (a := a k) (n := Q.len (ε + δ)) (d := Q.len δ) (fun i => Nat.le_floor (by
      rw [Nat.cast_add, add_mul]; gcongr <;> exact Nat.floor_le (by positivity)))
      (o k) (r.mono fun i r => dvd r.1 (by simp [r.2, -map_pow])) (isMonic_at i ε) (isMonic_at (mul_mem i (h k)) (ε + δ))
    have w := each_of_mem ((c J.long.toActs).idem k) v
    rw [onBlocks_one m J.joint.ratio p, 𝒜.oper_sub .id (isMonic_at (a := fun i => b i * a k i) (mul_mem i (h k)) _).rem] at this
    replace u : x ∈ kernelAt .. := u
    simp only [kernelAt, Acts.rem, Lin.Map.mem_preimage, Lin.Sub.mem_bot, Pi.mul_apply] at u ⊢
    simpa [w, u, Acts.rem, -map_mul] using congrArg (· x) this
  have B : dist (P.mix fun k => kernelAt κ 𝒜.toActs (b * a k) ε) (P.mix fun k => kernelAt κ 𝒜.toActs (b * a k) (ε + δ)) ≤ δ := by
    grw [P.dist_mix (f _) (f _), sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (dist_kernelAt (mul_mem i (h k)) ..) (rk_nonneg (P k))]
    simp [← sum_mul, P.sum_rk, abs_of_nonneg z]
  rw [dist_eq_two_mul_excess, rk_preimage_eq (bijective_shear J.joint.ratio), P.rk_mix (f _)]
  simp only [rk_kernelAt i, rk_kernelAt (mul_mem i (h _)), ← sum_mul, P.sum_rk, one_mul, add_sub_cancel_right]
  grw [← corank_ker_shear_sub_blockShear_le m J.joint l]
  refine mul_le_mul_of_nonneg_left (.trans (excess_mono₃ (le_inf le_rfl le_top) fun x w => ?_) <|
    (excess_inf_inf ..).trans (add_le_add_left ((excess_le_dist₂ ..).trans B) _)) zero_le_two
  have := A w.1; replace w := (Lin.Sub.mem_inf.1 w).2
  simp only [Lin.Map.mem_preimage, Lin.Sub.mem_bot, Lin.Map.sub_apply, sub_eq_zero] at *; rwa [w]

theorem exists_cuts {N : Type} {v : N → τ → Qbar} (h : ∀ x, v x ∈ integralFunctions₂ R) {a : ℕ → N} (d : ∀ m n, m < n → Differ R (v (a m)) (v (a n))) :
    ∃ c : Cuts K J.long.sites, ∀ (κ : Type) [Finite κ] ε, ∀ b ∈ integralFunctions₂ R, c.Splits a
      (·.elim ((shear κ J.both.toActs).preimage (kernelAt κ 𝒜.toActs b ε)) fun x => kernelAt κ 𝒜.toActs (b * v x) ε) := by
  choose P P' e o l using fun n : ℕ => J.exists_partition (fun k : Fin ((n + 1) * (n + 1)) => h (a k))
    (fun j k n => n.lt_or_gt.elim (d j k) fun l => (d k j l).symm) (δ := 1 / (n + 1)) (by positivity) (by simp [field]) n.cast_add_one_pos
  refine ⟨⟨_, P, P', e, o⟩, fun κ _ ε b i => ⟨fun x => J.off_kernelAt (mul_mem i (h x)) ε, ?_⟩⟩
  have t := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg) ((t.eventually_gt_atTop (Nat.card κ)).mono fun n p => ?_) <|
    (((t.const_div_atTop 1).add ((t.const_div_atTop (Nat.card κ)).const_mul (Nat.card κ : ℝ))).const_mul 2).trans (by simp)
  simpa only [kernelAt, len_max] using! l n κ i (le_max_right ε 0) p

theorem eventually_generic {N : Type} {l : Filter N} [CountableInterFilter l] {v : N → τ → Qbar} (h : ∀ x, v x ∈ integralFunctions₂ R)
    (d : ∀ y, ∀ᶠ x in l, Differ R (v y) (v x)) (f : J.both.sites.Finite) {E : SubField K} (e : IsPart E) {q} (i : q ∈ integralFunctions₂ R) :
    ∀ᶠ x in l, J.Generic E q (v x) := by
  obtain ⟨I, _, σ, _, A, fin, rfl⟩ := e
  obtain ⟨g, -, o⟩ := exists_perm_off_family J.long.countable (X := fun _ : Unit => (⊤ : K.Sub Unit)) (fun _ => Class.top _) A
  have m (k : ℤ) : (fun j => k * q j) ∈ integralFunctions₂ R := mul_mem (intCast_mem _ k) i
  let s : I ⊕ ℕ × ℤ × ℚ → Type := Sum.elim σ (Fin ·.1)
  have fs (j) : Finite (s j) := j.rec ‹_› fun _ => inferInstanceAs (Finite (Fin _))
  let Y (j) : Option N → K.Sub (s j) := j.rec (fun j _ => perm g (A j)) fun p x => x.elim
    ((shear (Fin p.1) J.both.toActs).preimage (kernelAt _ 𝒜.toActs (fun j => p.2.1 * q j) p.2.2)) fun x => kernelAt (Fin p.1) 𝒜.toActs ((fun j => p.2.1 * q j) * v x) p.2.2
  have w {n b} (m : b ∈ integralFunctions₂ R) (ε) : On J.both.sites (kernelAt (Fin n) 𝒜.toActs b ε) := J.sites_both ▸ On.inl (on_kernelAt 𝒜 m ε)
  refine (eventually_shared d (Y := Y) J.long.countable
    (Sum.rec (fun j => (finitary_perm g (fin j)).imp fun _ h => ⟨h.1, fun _ => h.2⟩) fun p => ⟨_, f, Option.rec
      ((hasMap_shear (κ := Fin p.1) J.both.on_act).preimage (w (m _) _)) fun x => w (mul_mem (m _) (h x)) _⟩)
    (Sum.rec (fun j _ => o j) fun p x => J.off_kernelAt (κ := Fin p.1) (mul_mem (m _) (h x)) _)
    fun a d => (J.exists_cuts h d).imp fun c k => Sum.rec (fun j => .const (o j)) fun p => k (Fin p.1) _ _ (m _)).mono fun x ⟨F, φ, r⟩ => ?_
  have le : SubField.gen A ≤ .gen fun j => perm g (A j) := SubField.gen_le.2 fun j => (SubField.perm_iff g).1 (SubField.gen_le.1 le_rfl j)
  have mem (κ : Type) [Finite κ] (k ε) : off J.long.sites F (kernelAt κ 𝒜.toActs ((fun j => (k : ℤ) * q j) * v x) ε) :=
    ⟨kernelAt_mem (mul_mem (m k) (h x)) F.closed (fun n ε => (r (.inr (n, k, ε))).1) ε, J.off_kernelAt (mul_mem (m k) (h x)) ε⟩
  have as (k : ℤ) : (fun j => k * (q * v x) j) = (fun j => k * q j) * v x := funext fun _ => (mul_assoc ..).symm
  refine ⟨φ.restrict (sInf_le ⟨le.trans (SubField.gen_le.2 fun j => (r (.inl j)).1), fun κ _ k ε => as k ▸ (mem κ k ε).1⟩),
    fun y => φ.eq_self J.long.countable (A := fun j => perm g (A j)) (fun j => ⟨⟨(r (.inl j)).1, o j⟩, (r (.inl j)).2⟩) ⟨le y.1, y.2⟩, fun κ _ k ε => ?_⟩
  obtain ⟨n, e, u, u'⟩ := exists_renames (Q := Q) (R := R) (L := K) κ
  rw [as]
  refine Rat.denseRange_cast.induction_on ε (isClosed_eq (φ.continuous (mem κ k) (continuous_kernelAt (mul_mem (m k) (h x))))
    ((Lin.Map.continuous_preimage _).comp (continuous_kernelAt (m k)))) fun ε => ?_
  simp only [← reindex_kernelAt (u _)]
  exact (φ.map_reindex e (mem ..)).trans <| (congrArg (Lin.Sub.reindex e) (r (.inr (n, k, ε))).2).trans <|
    (u' J.both.toActs fun _ _ => .of fun p' p => if p'.1 = p.1 ∧ p'.2.1 = p.1 + p.2 then 1 else 0).preimage _

end Joint
end RankTwoForms.Integers.Gauss
