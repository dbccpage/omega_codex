import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.GenericColength
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Formulas

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Forms
open Filter Topology LinearMap fwdDiff
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {c : AddSubmonoid M.Λ} {P Q : NefGradedModule M R} {a μ : M.nef} {n : ℕ} {s : Fin n → M.S}

@[simp] def diffs (f : M.nef → ℝ) : List M.nef → M.nef → ℝ
  | [] => f
  | μ :: p => Δ_[μ] (diffs f p)

theorem diffs_diff (f : M.nef → ℝ) (p) : diffs (Δ_[μ] f) p = Δ_[μ] (diffs f p) := by
  induction p with
  | nil => rfl
  | cons ν p h => ext a; simp only [diffs, h, fwdDiff, add_right_comm a μ]; ring

theorem diffs_ofFn (f : M.nef → ℝ) (μ : Fin n → M.nef) (a) :
    diffs f (.ofFn μ) a = ∑ I : Finset (Fin n), (-1) ^ (n - I.card) * f (a + ∑ i ∈ I, μ i) := by
  suffices ∀ p : List (Fin n), p.Nodup → diffs f (p.map μ) a = ∑ I ∈ p.toFinset.powerset, (-1) ^ (p.length - I.card) * f (a + ∑ i ∈ I, μ i) by
    simpa [List.ofFn_eq_map] using this _ (List.nodup_finRange n)
  intro p d
  induction p generalizing a with
  | nil => simp
  | cons i p h =>
    rw [List.nodup_cons] at d
    rw [List.map_cons, diffs, fwdDiff, h _ d.2, h _ d.2, List.toFinset_cons, Finset.sum_powerset_insert (by simp [d]), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    congr! 1 with I m
    rw [Finset.mem_powerset] at m
    have k : i ∉ I := fun k => d.1 (by simpa using m k)
    have := (Finset.card_le_card m).trans p.toFinset_card_le
    simp [k, Nat.sub_add_comm this, pow_succ, add_assoc]; ring

def gap (P : NefGradedModule M R) (a μ : M.nef) (s : Fin n → M.S) : ℝ := ∑ I : Finset (Fin n), P.hilbert (a + I.card • μ) - 2 * rlen (range (P.koszul a μ s))

theorem gap_shift (b) : gap (P.shift b) a μ s = gap P (b + a) μ s :=
  congrArg (fun d : Finset (Fin n) → M.nef => ∑ I, P.hilbert (d I) - 2 * rlen (range (.pi fun I =>
    ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (· < i)).card • (P.act (d (I.erase i)) (d I) (s i) ∘ₗ .proj (φ := fun I => P.obj (d I)) (I.erase i)))))
    (funext fun I => (add_assoc b a (I.card • μ)).symm)

section
variable [∀ a, Short R (P.obj a)] [∀ a, Short R (Q.obj a)]

theorem le_gap (h : ∀ i, s i ∈ M.sec μ) : rlen (⨅ k, ker (P.act a (a + μ) (s k))) ≤ gap P a μ s := by
  let J (b) := ⨅ k, ker (P.act b (b + μ) (s k))
  have e : rlen (J (a + (∅ : Finset (Fin n)).card • μ)) = rlen (J a) := congrArg (fun b => rlen (J b)) (by simp)
  have u : J _ ≤ (ker (P.koszul a μ s)).map (proj ∅) := fun z m => ⟨Pi.single ∅ z, funext fun I => by
    simp only [NefGradedModule.koszul, pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, comp_apply, proj_apply]
    refine Finset.sum_eq_zero fun i k => smul_eq_zero_of_right _ ?_
    have (K : Finset (Fin n)) (b) (e : K = ∅ → b = a + K.card • μ + μ) :
        P.act _ b (s i) (Pi.single (M := fun I : Finset (Fin n) => P.obj (a + I.card • μ)) ∅ z K) = 0 := by
      obtain rfl | o := eq_or_ne K ∅
      · cases e rfl; exact (Submodule.mem_iInf _).1 m i
      · simp [o]
    exact this _ _ fun _ => by rw [← Finset.card_erase_add_one k, succ_nsmul, add_assoc], by exact (Pi.single_eq_same (M := fun I : Finset (Fin n) => P.obj (a + I.card • μ)) ∅ z :)⟩
  have v : range (P.koszul a μ s) ≤ ker (P.koszul a μ s) ⊓ ker (proj ∅) := by
    rintro _ ⟨z, rfl⟩; exact ⟨NefGradedModule.koszul_koszul h z, rfl⟩
  have t := (length_ker_add_range (P.koszul a μ s)).trans (realLength_pi _)
  change rlen (J a) ≤ ∑ I : Finset (Fin n), rlen (⊤ : Submodule R (P.obj (a + I.card • μ))) - _
  linarith [realLength_mono u, realLength_mono v, length_inf_ker_add_map (proj ∅) (ker (P.koszul a μ s))]

theorem hilbert_coker (u : P ⟶ Q) (a) : u.range.quot.hilbert a = Q.hilbert a - P.hilbert a + rlen (ker (u.app a)) := by
  change rlen (⊤ : Submodule R (_ ⧸ range (u.app a))) = rlen _ - rlen _ + _
  linarith [length_quotient_eq_sub (range (u.app a)), length_ker_add_range (u.app a)]

theorem gap_coker (h : ∀ i, s i ∈ M.sec μ) (u : P ⟶ Q) :
    gap u.range.quot a μ s ≤ gap P a μ s + gap Q a μ s + ∑ I : Finset (Fin n), rlen (ker (u.app (a + I.card • μ))) := by
  let F {P Q : NefGradedModule M R} (u : P ⟶ Q) := piMap fun I : Finset (Fin n) => u.app (a + I.card • μ)
  have e {P Q : NefGradedModule M R} (u : P ⟶ Q) : F u ∘ₗ P.koszul a μ s = Q.koszul a μ s ∘ₗ F u := LinearMap.ext fun x => funext (u.koszul_comm h x)
  have e₁ := length_inf_ker_add_map (F u.range.mkQ) (range (Q.koszul a μ s))
  have e₂ := length_inf_ker_add_map (F u) (range (P.koszul a μ s))
  rw [← range_comp, e] at e₁ e₂; rw [range_comp] at e₂
  have l : range (Q.koszul a μ s) ⊓ ker (F u.range.mkQ) ≤ range (F u) ⊓ ker (Q.koszul a μ s) := by
    rintro _ ⟨⟨z, rfl⟩, m⟩
    choose x k using fun I => (Submodule.Quotient.mk_eq_zero _).1 (congrFun m I)
    exact ⟨⟨x, funext k⟩, NefGradedModule.koszul_koszul h z⟩
  have t : _ = ∑ I : Finset (Fin n), P.hilbert (a + I.card • μ) := (length_ker_add_range (F u)).trans (realLength_pi _)
  simp only [gap, hilbert_coker, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [realLength_mono l, length_inf_ker_add_map (Q.koszul a μ s) (range (F u)), realLength_mono (range_comp_le_range (F u.range.mkQ) (u.range.quot.koszul a μ s)),
    realLength_mono (inf_le_right (a := range (P.koszul a μ s)) (b := ker (F u)))]

variable (P) in
def Sect.map (x : Sect M) : P.shift 0 ⟶ P.shift x.deg := P.times (x.mem_sub (zero_add _))

theorem cut_le_coker (x : Sect M) (xs a) : cut (⊥ : P.Sub) (x ::ₘ xs) a ≤ cut (⊥ : (x.map P).range.quot.Sub) xs a := by
  rw [cut_eq _ (x.deg + (a + total Sect.deg xs)) (by simp; abel), cut]
  generalize a + total Sect.deg xs = b
  let N := range (P.act (0 + b) (x.deg + b) x.val)
  have l : ideal (⊥ : (x.map P).range.quot.Sub) xs b ≤ (ideal (⊥ : P.Sub) xs (x.deg + b)).map N.mkQ := by
    refine sup_le bot_le (iSup₂_le fun y m => iSup₂_le fun a e => ?_)
    rintro _ ⟨⟨z⟩, rfl⟩
    refine ⟨_, Submodule.mem_sup_right (le_iSup₂ (f := fun y _ => mult P y _) y m ?_), ((x.map P).range.quot_act (y.mem_sub e) z).symm⟩
    rw [mult_eq (a := x.deg + a) (by rw [add_assoc, e])]; exact ⟨z, rfl⟩
  have k := (realLength_mono l).trans_eq (length_map_mkQ _ N)
  rw [colength, colength, ideal_cons, mult_eq (a := 0 + b) (by abel), sup_comm]
  have : rlen (⊤ : Submodule R ((x.map P).range.quot.obj b)) = _ := length_quotient_eq_sub N
  linarith

end

theorem eventually_least_le (p : List (Sys c)) {ι : Type} {l : Filter ι} (P : ι → NefGradedModule M R) [∀ i a, Short R ((P i).obj a)] {f : M.nef → ℝ}
    (b : ∀ a, Tendsto (fun i => (P i).hilbert a) l (𝓝 (f a)))
    (g : ∀ {μ : M.nef} {n} {s : Fin n → M.S}, M.IsNet μ s → ∀ a, Tendsto (fun i => gap (P i) a μ s) l (𝓝 0)) {r}
    (o : diffs f (p.map (·.deg)) a < r) : ∀ᶠ i in l, least (⊥ : (P i).Sub) (p : Multiset (Sys c)) a ≤ r := by
  induction p generalizing ι f with
  | nil =>
    refine ((b a).eventually_le_const o).mono fun i h => (least_le _ .zero a).trans ?_
    rw [cut_eq _ a (by simp)]; simpa [colength] using! h
  | cons L p k =>
    let u (j : ι × L.space) := (L.free.sect j.2).map (P j.1)
    have π : Tendsto Prod.fst (l.curry (generic L.space)) l := tendsto_fst.mono_left curry_le_prod
    have z (a) : Tendsto (fun j => rlen (ker ((u j).app a))) (l.curry (generic _)) (𝓝 0) := by
      refine tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le (realLength_nonneg _), fun ε p => ?_⟩
      refine ((L.free.tendsto_kernel b (fun h a => squeeze_zero (fun _ => realLength_nonneg _) (fun _ => le_gap (M.net_mem h)) (g h a))
        (0 + a)).eventually_lt_const p).mono fun i h => ((L.free.semi ..).tendsto.eventually_lt_const h).mono fun x h => (realLength_mono fun z m => ?_).trans_lt h
      simpa [nulls] using (mem_null (x := L.free.sect x) (by simp [add_comm])).2 m
    refine (k (l := l.curry (generic _)) (fun j => (u j).range.quot) (f := Δ_[L.deg.1] f) (fun a => ?_) (fun {μ n s} h a => ?_)
      (by rwa [diffs_diff])).mono (f := l) fun i h => ?_
    · simp only [hilbert_coker]
      convert (((b (L.deg + a)).sub (b (0 + a))).comp π).add (z a) using 2; exacts [rfl, by simp [fwdDiff, add_comm]]
    · refine squeeze_zero (fun _ => (realLength_nonneg _).trans (le_gap (M.net_mem h))) (fun j => gap_coker (M.net_mem h) (u j)) ?_
      simp only [gap_shift]
      simpa using (((g h _).add (g h _)).comp π).add (tendsto_finsetSum .univ fun (I : Finset (Fin n)) _ => z (a + I.card • μ))
    · obtain ⟨x, h⟩ := Eventually.exists (f := generic L.space) h
      exact le_trans (le_ciInf fun xs => (least_le _ (.cons ⟨x, rfl⟩ xs.2) a).trans (cut_le_coker ..)) h

theorem least_bot [∀ a, Short R (P.obj a)] (h : P.Regular) (p : List (Sys c)) (a) :
    least (⊥ : P.Sub) (p : Multiset (Sys c)) a = diffs P.hilbert (p.map (·.deg)) a := by
  have u (p : List (Sys c)) (a) : least (⊥ : P.Sub) (p : Multiset (Sys c)) a ≤ diffs P.hilbert (p.map (·.deg)) a :=
    le_of_forall_gt_imp_ge_of_dense fun r o => eventually_const.1 <| eventually_least_le p (l := (⊤ : Filter Unit)) (fun _ => P)
      (fun _ => tendsto_const_nhds) (fun k a => by simp [gap, (NefGradedModule.regular_iff_half fun _ => len_ne_top _).1 h _ _ _ k]) o
  induction p generalizing a with
  | nil => exact (u ..).antisymm (le_ciInf fun ⟨xs, h⟩ => by
      obtain rfl := Multiset.rel_zero_right.1 h
      rw [cut_eq _ a (by simp)]; simp [colength]; rfl)
  | cons L p k =>
    refine (u ..).antisymm ?_
    rw [List.map_cons, diffs, fwdDiff, ← k, ← k, sub_le_iff_le_add']; exact least_add_le ..

end SteinbergRankThree.Bundles.Curves.Forms
