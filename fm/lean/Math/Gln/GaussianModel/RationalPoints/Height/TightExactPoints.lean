import Gln.GaussianModel.RationalPoints.Height.Pairing

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Herm Point Asymptotics
variable {k : Type} [Field k] [Ground k] {ι σ : Type} {I : Type*} [Finite ι] [Fintype σ] {L : Lin} [World L] [Module k L.M] [Scalars k L]

theorem NearExact.quadratic {R : ℕ → LPoint (σ → M k) L} [∀ n, (R n).Full] {e : ℕ → ℝ} (h : NearExact R e) {H : (σ → GaussianInt) → ℕ → ℝ}
    (hH : ∀ a n, H a n = ht (R n fun p => line (M.row a p)) / 2) :
    (∀ a b, (H (a + b) + H (a - b) - (2 • H a + 2 • H b)) =O[⊤] e) ∧ ∀ (c : GaussianInt) a, (H (c • a) - c.norm • H a) =O[⊤] e := by
  let O : Submodule ℂ (ℕ → ℂ) := ⟨⟨⟨{f | f =O[⊤] e}, IsBigO.add⟩, isBigO_zero ..⟩, fun c _ h => IsBigO.const_smul_left h c⟩
  let π : (ℕ → ℝ) →+ (ℕ → ℂ) ⧸ O := O.mkQ.toAddMonoidHom.comp (Complex.ofRealHom.toAddMonoidHom.compLeft ℕ)
  have hπ f : f =O[⊤] e ↔ π f = 0 := Complex.isBigO_ofReal_left.symm.trans (Submodule.Quotient.mk_eq_zero O).symm
  clear_value π
  obtain ⟨χ, adds, -, of⟩ := Vect.exists_adds (fun E => π fun n => ht (R n E) / 2) fun f K E F a b d q q' => by
    rw [← sub_eq_zero, ← map_add, ← map_sub, ← hπ]
    refine ((h.isBigO f b d q ⊤).const_mul_left (1 / 2)).congr_left fun n => ?_
    simp only [loss, ← LPoint.ker_eq _ f b a q', ← LPoint.image _ f b d q, Pi.sub_apply, Pi.add_apply]; ring
  have z : χ (.L k 0) = 0 := by simpa [← Pi.zero_def] using of (ι := Unit) (.const ⊤)
  have mul a (n : ℤ) : χ (.L k (n • square a)) = n • χ (.L k (square a)) := by simpa only [z, zero_add, sub_zero] using adds.determinantal.add_zsmul 0 a n
  have val a : π (H a) = (-2 : ℤ) • χ (.L k (square a)) := by
    rw [← mul, funext (hH a), ← of (Subbundle.line.comp _), Vect.of_line, neg_smul, ofNat_zsmul]
  simp only [hπ, map_sub, map_add, map_nsmul, map_zsmul, val]
  refine ⟨fun a b => ?_, fun c a => by rw [sq_smul, mul, smul_comm, sub_self]⟩
  have form := adds.determinantal.sub_eq 0; simp only [z, zero_add, sub_zero] at form
  simp only [form, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub]; module

namespace Point

variable (k L) in
theorem slack_comb_le (a : σ → GaussianInt) :
    ∃ C : ℕ, ∀ P : σ → Point k L, (∀ j, Bdl (P j line)) → OnDistinctSites P → (comb a P).slack ≤ C * ∑ j, (P j).slack := by
  classical
  by_contra! n
  choose P h d lt using n
  have ex := nearExact_pi h d
  obtain ⟨par, mul⟩ := ex.quadratic (H := fun a n => (comb a (P n)).naive) fun a n => by rw [naive, comb_apply _ _ .line]
  have bound {f : ℕ → ℝ} (o : f =O[⊤] fun n => ∑ j, (P n j).slack) : ∃ C, ∀ n, f n ≤ C * ∑ j, (P n j).slack :=
    (isBigO_top.1 o).imp fun C l n => (le_abs_self _).trans (Real.norm_of_nonneg (ex.nonneg n) ▸ l n)
  suffices ∃ C, ∀ n, (comb a (P n)).slack ≤ C * ∑ j, (P n j).slack from
    let ⟨C, l⟩ := this; (lt ⌈C⌉₊).not_ge ((l _).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (ex.nonneg _)))
  clear lt
  induction a using Pi.single_induction with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨A, ha⟩ := ha; obtain ⟨B, hb⟩ := hb; obtain ⟨C, hc⟩ := bound (par a b)
    refine ⟨2 * A + 2 * B + C, fun n => ?_⟩
    have l := slack_nonneg ((d n).joint.comb_mem (h n) (a - b))
    have e := congrArg (degree (P n)) (sq_add_sq a b)
    simp only [map_add, map_nsmul, ← canonical_comb (h n) (d n)] at e
    specialize ha n; specialize hb n; specialize hc n
    rw [slack] at ha hb l ⊢; simp at e hc; linarith
  | single j c =>
    obtain ⟨C, hc⟩ := bound (mul c (Pi.single j 1))
    refine ⟨‖(c : ℂ)‖ ^ 2 + C, fun n => ?_⟩
    have l := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => slack_nonneg (h n j)) (Finset.mem_univ j)) (sq_nonneg ‖(c : ℂ)‖)
    specialize hc n
    simp only [comb_smul, (d _).joint.comb_single, one_smul, Pi.sub_apply, Pi.smul_apply] at hc ⊢
    rw [zsmul_eq_mul, GaussianInt.intCast_real_norm, ← Complex.sq_norm] at hc
    rw [slack] at l ⊢; rw [canonical_smul (h n j)]; linarith

variable (k L) in
theorem slack_add_le : ∃ C : ℕ, ∀ P Q : Point k L, Bdl (P line) → Bdl (Q line) → Indep (P line) (Q line) → (P + Q).slack ≤ C * (P.slack + Q.slack) :=
  (slack_comb_le k L ![1, 1]).imp fun C l P Q p q i => by simpa [(joint_of_indep i).comb_pair] using l ![P, Q] (by simp [p, q]) (on_distinct_sites_pair.2 i)

variable (k L) in
theorem slack_smul_le (a : GaussianInt) : ∃ C : ℕ, ∀ P : Point k L, Bdl (P line) → (a • P).slack ≤ C * P.slack :=
  (slack_comb_le k L fun _ : Unit => a).imp fun C l P p => by simpa [comb_unit] using l _ (fun _ => p) Subsingleton.pairwise

variable {P : Point k L}

theorem slack_of_exact (h : P.toL.Exact) : P.slack = 0 := by
  have mul := (((h.nearExact.comp fun _ : ℕ => ()).map (φ := fun p (_ : Unit) => p) (by fun_prop)).quadratic (H := fun a _ => (a () • P).naive) fun a _ => by
    rw [LPoint.map_apply _ _ (Subbundle.line.comp _)]; simp [naive, smul_apply, M.row]).2
  rw [slack, sub_eq_zero]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun r => ?_) (tendsto_tate (h.bdl.mem line))
  have := isBigO_zero_right_iff.1 (mul (2 ^ r : ℕ) 1) 0
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, natCast_smul, one_smul, Zsqrtd.norm_natCast, Pi.zero_apply,
    sub_eq_zero] at this
  rw [tate_eq, this]; norm_num [← mul_pow]

theorem exact_iff : P.toL.Exact ↔ Bdl (P line) ∧ P.slack = 0 := ⟨fun h => ⟨h.bdl.mem line, slack_of_exact h⟩, fun h => exact_of_slack h.1 h.2⟩

theorem canonical_of_exact (h : P.toL.Exact) : P.canonical = ht (P pencil) := by
  obtain ⟨p, z⟩ := exact_iff.1 h
  rw [slack] at z; linarith [canonical_le_pencil p, pencil_le p]

end Point

namespace Tight
variable {l : Filter I}

theorem const {P : Point k L} (p : Bdl (P line)) (z : P.slack = 0) : Tight l fun _ => P := ⟨fun _ => p, ⟨P.naive, by simp⟩, z ▸ tendsto_const_nhds⟩

theorem comp {J : Type*} {l' : Filter J} {P : I → Point k L} (h : Tight l P) {u : J → I} (t : Tendsto u l' l) : Tight l' fun j => P (u j) :=
  ⟨fun _ => h.isBundleLineTerm _, h.bounded.imp fun _ => t.eventually, h.slack.comp t⟩

section
variable {P : I → σ → Point k L} (h : ∀ j, Tight l (P · j))
include h

theorem tendsto_sum : Tendsto (fun i => ∑ j, (P i j).slack) l (𝓝 0) := by simpa using tendsto_finsetSum .univ fun j _ => (h j).slack

variable (d : ∀ i, OnDistinctSites (P i))
include d

theorem ht_le (E : (σ → M k) → Submodule k (ι → k)) : ∃ B, ∀ᶠ i in l, ht (pi (P i) E) ≤ B := by
  choose B hB using fun j => (h j).bounded
  refine ⟨Nat.card (formula E).β * ∑ j, B j * 2, (eventually_all.2 hB).mono fun i b => ((d i).joint.ht_pi_le (fun j => (h j).isBundleLineTerm i) E).trans ?_⟩
  gcongr with j; exact (div_le_iff₀ two_pos).1 (b j)

protected theorem comb (a) : Tight l fun i => comb a (P i) := by
  have b i : Bdl (comb a (P i) line) := (d i).joint.comb_mem (fun j => (h j).isBundleLineTerm i) a
  obtain ⟨C, hC⟩ := slack_comb_le k L a
  obtain ⟨B, hB⟩ := ht_le h d fun p => line (M.row a p)
  exact ⟨b, ⟨B / 2, hB.mono fun i b => by rw [naive, comb_apply _ _ .line]; gcongr⟩,
    squeeze_zero (fun i => slack_nonneg (b i)) (fun i => hC _ (fun j => (h j).isBundleLineTerm i) (d i)) (by simpa using (tendsto_sum h).const_mul (C : ℝ))⟩

theorem tendsto_degree {A : QuotientVectorBundle (σ → M k)} {N} (e : A.cls = .L k N) :
    Tendsto (fun i => ht (pi (P i) A.bot) - ht (pi (P i) A.top) - degree (P i) N) l (𝓝 0) := by
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 u => ?_
  choose B hB using fun j => ht_le h d fun p => line (p j)
  obtain ⟨f, hf⟩ := (nearExact_pi (fun i j => (h j).isBundleLineTerm i) d).exists_linear (c := fun _ => 1) (𝒰 := 𝒰) (fun i => (d i).joint.lines ▸ d i) (by simp)
    (by simpa using (tendsto_sum h).mono_left u) (((eventually_all.2 hB).filter_mono u).mono fun i b j => (one_mul _).trans_le ((b j).trans (Finite.le_ciSup B j)))
  simp only [one_mul] at hf
  have sq a : Tendsto (fun i => degree (P i) (square a)) 𝒰 (𝓝 (f (square a))) := by
    have b : Subbundle fun p : σ → M k => line (M.row a p) := Subbundle.line.comp _
    convert ((hf (.sub b) _ ((Vect.of_eq b).symm.trans (Vect.of_line a))).div_const (-2)).sub ((Tight.comb h d a).slack.mono_left u) using 2 with i
    · rw [← canonical_comb (fun j => (h j).isBundleLineTerm i) (d i), Point.slack, naive, comb_apply _ _ .line]; simp
    · simp
  refine sub_self (f N) ▸ (hf A N e).sub ?_
  clear e
  induction N using Herm.induction with
  | zero => simpa using tendsto_const_nhds
  | add N a ih => simpa using ih.add (sq a)
  | sub N a ih => simpa using ih.sub (sq a)

end

variable {P Q : I → Point k L}

protected theorem smul (p : Tight l P) (a : GaussianInt) : Tight l fun i => a • P i := by
  simpa only [comb_unit] using Tight.comb (P := fun i (_ : Unit) => P i) (fun _ => p) (fun _ => Subsingleton.pairwise) fun _ => a

protected theorem add (p : Tight l P) (q : Tight l Q) (d : ∀ i, Indep (P i line) (Q i line)) : Tight l fun i => P i + Q i := by
  simpa [(joint_of_indep (d _)).comb_pair] using Tight.comb (l := l) (P := fun i => ![P i, Q i]) (by simp [p, q]) (fun i => on_distinct_sites_pair.2 (d i)) ![1, 1]

end Tight

theorem Point.degree_of_slack {P : σ → Point k L} (h : ∀ j, Bdl (P j line)) (d : OnDistinctSites P) (z : ∀ j, (P j).slack = 0) {A : QuotientVectorBundle (σ → M k)} {N}
    (e : A.cls = .L k N) : ht (pi P A.bot) - ht (pi P A.top) = degree P N := by
  have := Tight.tendsto_degree (l := pure ()) (P := fun _ : Unit => P) (fun j => Tight.const (h j) (z j)) (fun _ => d) e
  rwa [tendsto_const_nhds_iff, sub_eq_zero] at this

end GaussianFoundations.Points
