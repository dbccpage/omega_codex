import Gln.GaussianModel.SteinbergForms.Minors.Nets.PartialKoszulComplex
import Gln.GaussianModel.SteinbergForms.Minors.Nets.RootsAndLeaves
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.ForestKoszulComplex

noncomputable section
namespace SteinbergForms.Minors.Hanging
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard Function Filter Finset SteinbergRankThree.Picard.Stars
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Λ] [DecidableEq Λ] {F : Hanging ι Λ} {R : Roots K ι} {W : ι → Width} {S : Λ → Set Site} {L : Λ → Frame K 𝔾 Lam.Point} {w : ℝ} {μ ν : PiLine ι}

theorem Fits.exists_framings (f : F.Fits R W S L) : ∃ (T : Λ → Framing K) (x : Λ → 𝔾), (∀ b, (T b).frame.translate (x b) = L b) ∧
    (∀ b, (T b).source.sites ⊆ S b) ∧ ∀ b j, Lam.unitThicknessEdgeWidthCost * ((F.α b).peak + F.load (.inr b)) < (T b).w j := by
  choose T x k using f.mem
  have e {T L : Frame K 𝔾 Lam.Point} {x} (k : T.translate x = L) : T.sites = L.sites ∧ L.width = T.width := k ▸ ⟨rfl, rfl⟩
  exact ⟨T, x, k, fun b => (e (k b)).1.trans_subset (f.subset b), fun b j => lt_of_mul_lt_mul_left ((f.wide b j).trans_eq (congrFun (e (k b)).2 j)) rate_pos.le⟩

theorem Fits.exact_net (f : F.Fits R W S L) {h} {q : Fin h → σ → _} (net : IsNet μ w q) (w0 : 0 < w) {A : ℕ → R.At} {d : ℕ → PiLine ι}
    (e : ∀ a ≤ h, d a = ν + (a + 1) • μ) (holds : ∀ a ≤ h, (A a).Holds W w (d a)) :
    Picard.Modules.Exact (fun a c => ((A a).op (A (a + 1)) (q c)).val) (fun a => (A a).line W w (d a) ⊓ univ.inf fun b => (L b).space)
      (fun a => F.netDiagonalSum (A a).frame L) 0 := by
  obtain ⟨T, x, k, sub, wide⟩ := f.exists_framings
  obtain rfl : _ = L := funext k
  refine (f.acyclic (fun _ => T) x (fun _ _ => rfl) (fun _ => sub) holds .inl A (fun _ _ => rfl) (by simp) net w0 (fun a l γ => ?_)
    (T · |>.w) wide (fun _ _ _ => le_rfl) w0 ν fun a l => .of_forall fun i g z => ?_).elim Acyclic.exact
  · filter_upwards [(holds a l.le).same γ, (holds _ l).same γ] with i p q
    ext z; refine (congrFun q z).trans (.trans ?_ (congrArg (· z * _) p.symm)); simp [e a l.le, e _ l]; ring
  · simp [Line.weight, e a l, comp_def]; ring

theorem Fits.exact_leaves {L : ℕ → Λ → _} (f : F.Fits R W S (L 0)) {A : R.At} (holds : A.Holds W w μ) {ρ : κ → _} (B : FrameNet K ρ) (p : κ ↪ Λ) {k}
    (e : ∀ a i, L a (p i) = B.frame (k + a) i) (rest : ∀ a, ∀ b ∉ Set.range p, L a b = L 0 b) (s : ∀ i, B.R.sites i ⊆ S (p i))
    (l : k + netSize σ ρ ≤ B.length) :
    Picard.Modules.Exact (fun a => B.op (k + a)) (fun a => A.line W w μ ⊓ univ.inf fun b => (L a b).space) (fun a => F.netDiagonalSum A.frame (L a)) 0 := by
  obtain ⟨T, x, eq, sub, fit⟩ := f.exists_framings
  obtain ⟨t, t0, wide⟩ := (eventually_all.2 fun i => eventually_all.2 fun j =>
    ((continuous_const_mul (ρ i j : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_lt_const <| sub_pos.2 <|
    lt_of_mul_lt_mul_left (c := (B.A k).w i j) ((f.wide (p i) j).trans_eq (congrArg (·.width j) (e 0 i))) rate_pos.le).exists_gt
  have nonneg (b) : 0 ≤ Lam.unitThicknessEdgeWidthCost * ((F.α b).peak + F.load (.inr b)) :=
    mul_nonneg (by simp) (add_nonneg (F.α b).peak_nonneg (sum_nonneg fun c _ => (F.α c).peak_nonneg))
  have q := B.pos.le
  have width (a) (o : a ≤ netSize σ ρ) (i j) : (B.A (k + a)).w i j = (B.A k).w i j + (a * ρ i j : ℕ) * B.w := by
    rw [B.w_eq (by omega), B.w_eq (a := k) (by omega)]; push_cast; ring
  have all {q : Λ → Prop} (x : ∀ i, q (p i)) (y : ∀ b, (¬∃ i, p i = b) → q b) (b) : q b := by clear * - x y; grind
  have inj := p.injective
  let U (a) := extend p (B.A (k + a)).framings T
  have frame (a) : L a = fun c => (U a c).frame.translate (extend p 1 x c) :=
    funext (all (by simp [U, inj.extend_apply, e]) fun b o => by simp only [U, extend_apply' _ _ _ o, eq, rest a b o])
  have op (a) (o : a < netSize σ ρ) (c y) : ((B.A (k + a)).op (B.A (k + (a + 1))) (B.net c)).val y = B.op (k + a) c y := by
    rw [FrameNet.op, ite_eq_left (by omega)]; rfl
  simp only [frame]
  refine (f.acyclic U (extend p 1 x) (fun a => all (fun i => ?_) fun b o => ?_) (fun a => all (fun i => ?_) fun b o => ?_) (fun _ _ => holds) (p.trans .inr)
    (fun a => B.A (k + a)) (fun _ _ => inj.extend_apply ..) ?_ B.isNet B.pos (fun a o => B.same (a := k + a) (by omega))
    (extend p (fun i j => (B.A k).w i j - ρ i j * t) (T · |>.w)) (all (fun i j => ?_) fun b o => ?_) (fun a u => all (fun i j => ?_) fun b o => ?_) t0 μ
    fun a o => ?_).elim fun m n => (m.congr (fun _ _ => rfl) fun a o c y _ => op a o c y).exact (n.congr (fun _ _ => rfl) fun a o c y _ => op a o c y)
  · simp only [U, inj.extend_apply]
  · simp only [U, extend_apply' _ _ _ o]
  · dsimp only [U]; rw [inj.extend_apply]; exact ((B.A _).subset i).trans (s i)
  · dsimp only [U]; rw [extend_apply' _ _ _ o]; exact sub b
  · rintro a (_ | c) o; exacts [rfl, by simp only [U, Sum.elim_inr, extend_apply' (f := p) _ _ c (by simpa using o)]]
  · rw [inj.extend_apply]; exact lt_sub_comm.1 (wide i j)
  · rw [extend_apply' _ _ _ o]; exact fit b
  · simp [U, inj.extend_apply, width a u, add_assoc]; positivity
  · simp only [U, extend_apply' _ _ _ o, le_rfl]
  · filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (scaledExponent_add ((B.A k).pos i j).le (mul_nonneg (a * ρ i j).cast_nonneg q)).and <|
      (eventually_exponent_eq_add_sub (mul_nonneg (ρ i j : ℕ).cast_nonneg t0.le) (t := (B.A k).w i j) (by linarith [wide i j, nonneg (p i)])).and
        ((eventually_exponent_nat_mul (a * ρ i j) B.w).and (eventually_exponent_nat_mul (ρ i j) t))] with i r g z
    rw [mul_right_comm]; congr 1
    simp only [piWeight, ← prod_compl_mul_prod (univ.map p), prod_map, mul_assoc]
    refine congrArg₂ _ (prod_congr rfl fun c o => by simp only [U, extend_apply' (f := p) _ _ c (by simpa using o)]) ?_
    simp only [U, inj.extend_apply, canons_ω, metric, ← prod_pow, ← prod_mul_distrib]
    exact prod_congr rfl fun c _ => prod_congr rfl fun j _ => by rw [width a o, (r c j).1, (r c j).2.1, (r c j).2.2.1, (r c j).2.2.2]; simp; ring

end SteinbergForms.Minors.Hanging
