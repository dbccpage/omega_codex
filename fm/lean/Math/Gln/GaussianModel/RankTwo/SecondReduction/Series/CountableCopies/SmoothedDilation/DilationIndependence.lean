import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.ThinDilation
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.TwoFrames
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Statement

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Gauss Function ValuedField Orbits Cells
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)
attribute [local irreducible] Acts.op

variable {κ : Type} [Finite κ] {S T : Set Site} {η : ℝ}

section
variable {Ω : Lin} [Tensor Ω] {f : Ω.Map κ κ} (b : Bijective f)
include b

theorem preimage_pow (o : (On Tᶜ).HasMap f) {Y : Ω.Sub Unit} (y : On T Y) : f.preimage (Y.pow κ) = Y.pow κ :=
  (eq_of_le_of_rk_le (pow_le_preimage o (by rwa [compl_compl])) (rk_preimage_eq b _).le).symm

theorem preimage_inf_sup (o : (On Tᶜ).HasMap f) {Y : ℕ → Ω.Sub Unit} (y : ∀ k, On T (Y k)) (s : Finset ℕ) (X : ℕ → Ω.Sub κ) :
    f.preimage (s.inf fun k => X k ⊔ (Y k).pow κ) = s.inf fun k => f.preimage (X k) ⊔ (Y k).pow κ := by
  trans s.inf fun k => f.preimage (X k ⊔ (Y k).pow κ); · ext; simp
  refine Finset.inf_congr rfl fun k _ => ?_
  have e (X) : f.preimage X = (f.inv b).image X := SetLike.ext fun x => ⟨fun m => Lin.Map.mem_image.2 ⟨f x, by simpa using m, by simp⟩,
    fun m => by obtain ⟨y, m, rfl⟩ := Lin.Map.mem_image.1 m; simpa⟩
  rw [e, Lin.Map.image_sup, ← e, ← e, preimage_pow b o (y k)]

theorem excess_preimage_eq (X Y) : exc (f.preimage X) (f.preimage Y) = exc X Y := by
  have e (X) : (f.inv b).preimage (f.preimage X) = X := by ext; simp
  exact (f.excess_preimage_le₄ ..).antisymm (by simpa only [e] using (f.inv b).excess_preimage_le₄ (f.preimage X) (f.preimage Y))

end

section
variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} [PolyClosed R] {K : Lin} [Tensor K] [ValuedField K] (𝒜 : Ordinary Q R K) (G : SubField K) (t : τ → Qbar)

structure Corrects (S : Set Site) (η : ℝ) (v : K.Map κ κ) : Prop where
  «on» : (On S).HasMap v
  act : v.act (ball 0) = ball 0
  mem : G.HasMap (dilate κ 𝒜.toActs t * v)
  near {a} (ε) : a ∈ integralFunctions₂ R → exc (kernelAt κ 𝒜.toActs a ε) (v.preimage (kernelAt κ 𝒜.toActs a ε)) ≤ η

variable {𝒜 G t} [Q.Linear]

theorem Corrects.avoid {v : K.Map κ κ} (h : Corrects 𝒜 G t S η v) (m : t ∈ integralFunctions₂ R) (c : T.Countable) (d : Disjoint 𝒜.sites T) :
    ∃ v : K.Map κ κ, Corrects 𝒜 G t Tᶜ η v := by
  obtain ⟨U, -, u, o⟩ := On.exists_countable h.on
  obtain ⟨V, -, i, off⟩ := exists_infinite_off (𝒜.countable.union c)
  obtain ⟨g, fix, l⟩ := exists_perm_into 𝒜.countable u i (by sites)
  have still {ι : Type} [Finite ι] {X : K.Sub ι} (o : On 𝒜.sites X) : perm g X = X := (on_iff 𝒜.countable).1 o g fix
  have e : (perm g).onMap (dilate κ 𝒜.toActs t) = dilate κ 𝒜.toActs t :=
    Lin.Map.graph_injective (by rw [← Hom.map_graph]; exact still (𝒜.on_oper (isOper_dilate m)))
  refine ⟨(perm g).onMap v, ?_, by simpa [move_act] using congrArg (move g ·) h.act, by simpa [e, Class.HasMap] using G.perm_mem g h.mem, fun ε a => ?_⟩
  · rw [Class.HasMap, ← Hom.map_graph]; exact on_perm.2 (On.mono o fun s n => by have := l ⟨s, n, rfl⟩; grind)
  · simpa only [← (perm g).excess_hom_eq _ (v.preimage _), Hom.map_preimage, still (on_kernelAt 𝒜 a ε)] using h.near ε a

theorem exists_corrects {𝒴 : Ordinary Q R K} {𝒥 : Ordinary (Q.mul Q) R K} (j : Kron 𝒴.toActs 𝒜.toActs 𝒥.toActs) (t : Frames.Uniformiser 𝒴)
    {b : (K.Map Unit Unit)ˣ} (s : Stairs (fun s => 𝒴.deep Unit (1 - s)) (b.1.act (ball 0))) (o : (On S).HasMap b.1) (l : 𝒴.sites ⊆ S) (d : Disjoint 𝒜.sites S)
    (m : G.HasMap b.1) (h : ∀ a : κ, ∃ n, Fits Q Q (Fin (n + 1)) (degrees Q a) ∧
      ∀ f, Basic (Fin (n + 1)) (degrees Q a) 𝒴.toActs 𝒥.toActs (fun κ _ => kernelAt κ 𝒴.toActs t.val) f → G.HasMap f)
    {k : ℕ} (p : 0 < k) (le : ∀ i u v, Block Q k i u v → u - v ≤ Q.len (1 / k) i) : ∃ v : K.Map κ κ, Corrects 𝒜 G t.val .univ (1 / k) v := by
  obtain ⟨γ, g, mem⟩ := exists_smoothing t j s o l d
  choose n f h using h
  choose w u e using fun a => (f a).exists_unitOn j p
  have unit {S} {u : (K.Map Unit Unit)ˣ} (h : UnitOn S u) : u.1.act (ball 0) = ball 0 := h.act.antisymm (by simpa [← act_mul] using act_mono u.1 h.act_inv)
  refine ⟨blocks fun a => (γ⁻¹ * w a * γ).1, on_univ _, ?_, ?_, fun {a} ε i => ?_⟩
  · have k (a) : (γ⁻¹ * w a * γ).1.act (ball 0) = ball 0 := by simp [unit g, unit (u a), unit (u := γ⁻¹) ⟨hasMap_inv g.on, g.act_inv, g.act⟩]
    choose v val using fun a => exists_hasValue (k a).le
    choose z onto using fun a => (act_ball_eq_iff (val a)).1 (k a)
    exact (act_ball_eq_iff (a' := blocks v) (.comp (.ofMat _) (.comp (.pi val) (.ofMat _)))).2 fun x => ⟨fun a => z a (fun _ => x a) (), by
      ext a; rw [blocks_apply]; exact congrFun (onto a _) ()⟩
  · choose δ q using fun a => (f a).exists_weight t j
    convert hasMap_blocks (P := G.toClass) (f := fun a => (γ⁻¹ * w a * γ * δ a).1) fun a => (mem (A := G.subring Unit) (f a) p (q a) (e a) (h a) ⟨m, hasMap_inv m⟩).1
    have ent (a) := (f a).entries (mem_integers_iff_forall_short_pow.2 @t.powers)
    have c (a) : Commute (γ⁻¹ * w a * γ) (δ a) :=
      have c := (commute_of_on (q a ▸ 𝒜.on_act (ent a)) g.on d).units_of_val.symm
      (c.inv_left.mul_left (.units_of_val (e a ▸ q a ▸ (f a).commute_thin j (ent a)))).mul_left c
    ext1 x
    simp only [(c _).eq, dilate_eq_blocks, ← q, Lin.Map.mul_apply, blocks_apply]; rfl
  have z : (0 : ℝ) ≤ 1 / k := by positivity
  have same : kernelAt κ 𝒜.toActs a (max ε 0) = kernelAt κ 𝒜.toActs a ε := by simp only [kernelAt, len_max]
  have off (ε) := On.mono (on_kernelAt (κ := κ) 𝒜 i ε) d.subset_compl_right
  refine (excess_mono₃ same.ge fun x m => ?_).trans ((excess_le_dist₂ ..).trans ((dist_kernelAt i (max ε 0) (max ε 0 + 1 / k)).trans (by simp)))
  have := each_mem (hasMap_inv g.on) (off ε) (thin_mem (k := k) j i (fun i u v b => ?_) (each_mem g.on (off _) m))
  · simpa [blocks_apply, each_apply, e] using this
  grw [le i u v b, ← len_max ε]
  simpa only [Width.len, add_mul] using Nat.le_floor (by push_cast; exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)))

theorem dilate_mul {L : Lin} (𝒜 : Acts Q R L) {a b} (x : a ∈ integralFunctions₂ R) (y : b ∈ integralFunctions₂ R) : dilate κ 𝒜 a * dilate κ 𝒜 b = dilate κ 𝒜 (b * a) :=
  Lin.Map.ext fun v => (𝒜.oper_oper (isOper_dilate x) (isOper_dilate y) (fun i p => by simpa using Acts.degree_affine_le (b i) 0 p) v).trans
    (𝒜.oper_ext (by simp [Polynomial.comp_assoc, mul_assoc]))

theorem act_dilate_le {a b} (x : a ∈ integralFunctions₂ R) (y : b ∈ integralFunctions₂ R) (e : ∀ᶠ i in τ.𝒰, b i * a i = t i) :
    (dilate κ 𝒜.toActs t).act (ball 0) ≤ (dilate κ 𝒜.toActs a).act (ball 0) := by
  rw [show dilate κ 𝒜.toActs t = dilate κ 𝒜.toActs (b * a) from (𝒜.oper_congr (isOper_dilate (mul_mem y x)) (e.mono fun _ e _ => by rw [← e]; rfl)).symm,
    ← dilate_mul _ x y, act_mul]
  exact act_mono _ (Frames.act_oper_le (isOper_dilate y) le_rfl)

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {P : F.Polys} {B : SubField F.K} {c : F.I → ℤ}

theorem traceless_of (unit : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i) (old : ∀ (κ : Type) [Finite κ] (k : ℕ) ε, B (kernelAt κ P.low.toActs (fun _ => k) ε))
    (h : ∀ (κ : Type) [Finite κ] (k : ℕ), 0 < k → ∃ v : F.K.Map κ κ, Corrects P.low (adjoin P.low.toActs B (equation F c)) (equation F c) .univ (1 / k) v) :
    Traceless P B c := fun K _ emb κ _ β S A D Y mβ act oβ l a oY => by
  have t := equation_mem F unit
  have pt (k : ℕ) : (fun i => k * equation F c i) ∈ integralFunctions₂ F.Integral := mul_mem (natCast_mem _ k) t
  obtain ⟨T, cT, lT, oY, oA⟩ : ∃ T : Set Site, T.Countable ∧ T ⊆ Sᶜ ∧ On T Y ∧ ∀ k, On T (A k) := by
    choose U l c o using fun k => On.exists_countable (a k).2
    obtain ⟨V, l', c', o'⟩ := On.exists_countable oY
    exact ⟨V ∪ ⋃ k, U k, c'.union (Set.countable_iUnion c), by simp [*], On.inl o', fun k => On.inr (On.mono (o k) (Set.subset_iUnion U k))⟩
  have oβ : (On Tᶜ).HasMap β := On.mono oβ (by grind)
  let d := dilate κ P.low.toActs (equation F c)
  have od : (On Tᶜ).HasMap d := On.mono (P.low.on_oper (isOper_dilate t)) (by grind)
  have bd : Bijective d := bijective_dilate (uniformiser unit P.isLimit_low) κ
  replace act : β.act (ball 0) = d.act (ball 0) := act.trans <|
    (act_dilate_le t (comp_fst_mem_integers F (F.int_mem c)) ((eventually_ne unit).mono fun _ h => mul_div_cancel₀ _ h)).antisymm
      (act_dilate_le (comp_fst_mem_integers F F.gen_mem) (comp_fst_mem_integers F (F.inv_mem unit)) (.of_forall fun _ => inv_mul_eq_div ..))
  have bβ : Bijective β := bijective_of_act ((uniformiser unit P.isLimit_low).ball_le_lattice.trans act.ge)
  let X := collision P κ (equation F c) A D
  let Z := β.preimage (collision P κ 1 A D)
  have mX : ground P B c (ValuedField.red X) := SubField.fibres_red <| Class.finsetInf _ fun k _ =>
    Class.sup _ (by simpa using! kernelAt_adjoin (κ := κ) P.low.toActs B (equation F c) k (D k)) (Class.pow _ (le_adjoin _ _ _ (a k).1))
  have mZ : ground P B c (ValuedField.red Z) := SubField.fibres_red <| le_adjoin _ B _ <| Class.HasMap.preimage mβ <| Class.finsetInf _ fun k _ =>
    Class.sup _ (by simpa using old κ k (D k)) (Class.pow _ (a k).1)
  have eX : d.preimage (collision P κ 1 A D) = X := (preimage_inf_sup bd od oA ..).trans <| Finset.inf_congr rfl fun k _ =>
    congrArg (· ⊔ _) (by simpa using preimage_dilate (ε := D k) (b := fun _ => k) t (natCast_mem _ k) bd)
  refine dist_le_zero.1 (ge_of_tendsto (by simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * D.support.card : ℝ))
    ((eventually_gt_atTop 0).mono fun k p => ?_))
  obtain ⟨v, h⟩ := (h κ k p).choose_spec.avoid t cT (by grind)
  have bv := bijective_of_act h.act.ge
  let u := β.inv bβ * (d * v)
  have au : u.act (ball 0) = ball 0 := by rw [act_mul, act_mul, h.act, ← act, ← act_mul, show β.inv bβ * β = 1 by ext; simp, act_one]
  obtain ⟨u', val⟩ := exists_hasValue au.le
  have s := (act_ball_eq_iff val).1 au
  have bu : Bijective u' := ⟨(Lin.Map.injective_iff_surjective _ rfl).2 s, s⟩
  have mu : (ground P B c).HasMap u' := (congrArg (ground P B c ·) val).mp (SubField.fibres_red ((Class.HasMap.inv (le_adjoin _ B _ mβ) bβ).comp h.mem))
  have ou : (On Tᶜ).HasMap (emb.onMap u') := by
    rw [Class.HasMap, emb.graph_onMap mu]; exact emb.on mu (val ▸ ValuedField.red.on ((oβ.inv bβ).comp (od.comp h.on)))
  have e : ValuedField.red (v.preimage X) = u'.preimage (ValuedField.red Z) :=
    eq_of_le_of_rk_le (fun _ m => Lin.Map.mem_preimage.2 <| val.mem m fun x m => by simpa [u, Z, ← eX] using m) (by simp [rk_preimage_eq, bu, bv, ← eX, bd, Z, bβ])
  have near : dist X (v.preimage X) ≤ 2 * D.support.card * (1 / k) := by
    have : exc X (v.preimage X) ≤ D.support.card * (1 / k) := by
      simpa [X, collision, preimage_inf_sup bv h.on oA] using (exc_finsetInf_le_sum₂ ..).trans <| Finset.sum_le_sum (s := D.support) fun j _ =>
        (excess_sup_sup _ ((A j).pow κ) _ ((A j).pow κ)).trans (add_le_add (h.near (D j) (pt j)) le_rfl)
    have r := rk_preimage_eq bv X
    rw [dist_eq_excess_add_excess]; simp only [exc, sup_comm] at this ⊢; linarith
  have b := emb.onMap_bijective mu bu
  change dist (exc _ (emb (ValuedField.red X))) (exc _ (emb (ValuedField.red Z))) ≤ _
  rw [← excess_preimage_eq b _ (emb (ValuedField.red Z)), preimage_pow b ou oY, ← emb.map_preimage mu mZ]
  grw [← near, ← ValuedField.red.dist_le, e, ← emb.dist_eq mX (mu.preimage mZ), Real.dist_eq, abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add']
  exacts [(excess_triangle₄ ..).trans (add_le_add le_rfl ((excess_le_dist₂ ..).trans (dist_comm ..).le)), (excess_triangle₄ ..).trans (add_le_add le_rfl (excess_le_dist₂ ..))]

end RankTwoForms.Integers.Series.Smooth
