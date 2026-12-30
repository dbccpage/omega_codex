import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.PartialKoszulComplex
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.NarrowNetGeneration
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Defs

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Finset Picard.Stars

theorem Stars.Acyclic.exact {L : Lin} [Ranked L] {h} {t : ℕ → Fin h → L.Map Unit Unit} {N Z} (k : Acyclic t N) (l : Acyclic t (N ⊓ Z)) :
    Modules.Exact t N Z 0 := by
  refine ⟨⊥, by simp, fun f m z => ?_⟩
  have e (f I) : Modules.koszul t f I = fun _ => diff t (f · ()) I := by ext; simp [diff_apply, Modules.koszul]
  obtain ⟨g, a, b⟩ := IsExact.quot k (Y := chains h Z) (by rwa [← InfHomClass.map_inf]) (x := (f · ())) (mem_chains.2 m) (mem_chains.2 fun I => e f I ▸ z I)
  exact ⟨fun I _ => g I, 0, zero_mem _, fun I => ⟨mem_chains.1 a I, sub_mem (e _ I ▸ mem_chains.1 b I) (zero_mem _)⟩⟩

namespace Hanging

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Λ]
  [DecidableEq Λ] {F : Hanging ι Λ} {R : Roots K ι} {W : ι → ℝ} {S : Λ → Set Site} {L : Λ → Frame K 𝔾 Lam.Point} {w : ℝ} {μ ν : PiLine ι}

omit [Nonempty ι] in
theorem Fits.exists_framings (f : F.Fits R W S L) : ∃ (T : Λ → Framing K) (x : Λ → 𝔾), (∀ b, (T b).frame.translate (x b) = L b) ∧
    (∀ b, (T b).source.sites ⊆ S b) ∧ ∀ b, graphCostWidth * ((F.α b).peak + F.load (.inr b)) < (T b).w := by
  choose T x k using f.mem
  have e {T L : Frame K 𝔾 Lam.Point} {x} (k : T.translate x = L) : T.sites = L.sites ∧ L.width = T.width := k ▸ ⟨rfl, rfl⟩
  exact ⟨T, x, k, fun b => (e (k b)).1.trans_subset (f.subset b), fun b => lt_of_mul_lt_mul_left ((f.wide b).trans_eq (e (k b)).2) rate_pos.le⟩

theorem Fits.exact_net (f : F.Fits R W S L) {h} {q : Fin h → σ → _} (net : IsNet μ w q) (w0 : 0 < w) {A : ℕ → R.At} {d : ℕ → PiLine ι}
    (e : ∀ a ≤ h, d a = ν + (a + 1) • μ) (holds : ∀ a ≤ h, (A a).Holds W w (d a)) :
    Modules.Exact (fun a c => ((A a).op (A (a + 1)) (q c)).val) (fun a => (A a).line W w (d a) ⊓ univ.inf fun b => (L b).space)
      (fun a => F.diagonalSum₂ (A a).frame L) 0 := by
  obtain ⟨T, x, k, sub, wide⟩ := f.exists_framings
  obtain rfl : _ = L := funext k
  refine (f.acyclic (fun _ => T) x (fun _ _ => rfl) (fun _ => sub) holds .inl A (fun _ _ => rfl) (by simp) net w0 (fun a l γ => ?_)
    (T · |>.w) wide (fun _ _ _ => le_rfl) w0 ν fun a l => .of_forall fun i g z => ?_).elim Acyclic.exact
  · filter_upwards [(holds a l.le).same γ, (holds _ l).same γ] with i p q
    ext z; refine (congrFun q z).trans (.trans ?_ (congrArg (· z * _) p.symm)); simp [e a l.le, e _ l]; ring
  · simp [Line.weight, e a l, comp_def]; ring

theorem Fits.exact_update_frame (f : F.Fits R W S L) {A : R.At} (holds : A.Holds W w μ) (B : FrameChainWithNet K) {b k} (e : L b = B.frame k) (s : B.sites ⊆ S b)
    (l : k + netSize σ ≤ B.length) :
    Modules.Exact (fun a => B.op (k + a)) (fun a => A.line W w μ ⊓ univ.inf fun c => (update L b (B.frame (k + a)) c).space)
      (fun a => F.diagonalSum₂ A.frame (update L b (B.frame (k + a)))) 0 := by
  obtain ⟨T, x, eq, sub, fit⟩ := f.exists_framings
  obtain ⟨t, t0, wide⟩ := exists_between (sub_pos.2 (lt_of_mul_lt_mul_left (c := (B.A k).w ()) ((f.wide b).trans_eq (congrArg _ e)) rate_pos.le))
  have p : 0 ≤ graphCostWidth * ((F.α b).peak + F.load (.inr b)) :=
    mul_nonneg (by simp) (add_nonneg (F.α b).peak_nonneg (sum_nonneg fun c _ => (F.α c).peak_nonneg))
  have q := B.pos.le
  have width (a) (o : a ≤ netSize σ) : (B.A (k + a)).w () = (B.A k).w () + a * B.w := by rw [B.w_eq (by omega), B.w_eq (a := k) (by omega)]; push_cast; ring
  let U (a) := update T b ((B.A (k + a)).framings ())
  have frame (a) : update L b (B.frame (k + a)) = fun c => (U a c).frame.translate (update x b 1 c) := by ext1 c; by_cases n : c = b <;> simp [U, n, eq]
  have op (a) (o : a < netSize σ) (c y) : ((B.A (k + a)).op (B.A (k + (a + 1))) (B.net c)).val y = B.op (k + a) c y := by rw [FrameChainWithNet.op, ite_eq_left (by omega)]; rfl
  simp only [frame]
  refine (f.acyclic U (update x b 1) (fun a c => ?_) (fun a c => ?_) (fun _ _ => holds) (.punit (.inr b)) (fun a => B.A (k + a)) (fun _ _ => update_self ..)
    ?_ B.isNet B.pos (fun a o => B.same ((B.A _).pos ()).le (B.w_succ (a := k + a) (by omega)))
    (update (T · |>.w) b ((B.A k).w () - t)) (fun c => ?_) (fun a o c => ?_) t0 μ fun a o => ?_).elim fun m n =>
      (m.congr (fun _ _ => rfl) fun a o c y _ => op a o c y).exact (n.congr (fun _ _ => rfl) fun a o c y _ => op a o c y)
  · by_cases n : c = b <;> simp [U, n]
  · exact (forall_update_iff T fun c T => T.source.sites ⊆ S c).2 ⟨((B.A _).subset ()).trans s, fun c _ => sub c⟩ c
  · rintro a (_ | c) n; exacts [rfl, by simp [U, show c ≠ b from fun e => n ⟨(), e ▸ rfl⟩]]
  · obtain rfl | n := eq_or_ne c b
    · rwa [update_self, lt_sub_comm]
    · rw [update_of_ne n]; exact fit c
  · by_cases n : c = b <;> simp [U, n, width a o, add_assoc]; positivity
  · filter_upwards [scaledExponent_add ((B.A k).pos ()).le (mul_nonneg a.cast_nonneg q), eventually_exponent_eq_add_sub t0.le (t := (B.A k).w ()) (by linarith), eventually_exponent_nat_mul a B.w]
      with i r s m g z
    rw [mul_right_comm]; congr 1
    simp only [piWeight, Fintype.prod_eq_prod_compl_mul b, mul_assoc]
    exact congrArg₂ _ (prod_congr rfl fun c n => by simp [U, show c ≠ b by simpa using n])
      (by simp [U, metric, width a o, r, s, m, Embedding.punit]; ring)

end Hanging

end SteinbergRankThree.Picard
