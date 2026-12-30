import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EndAbsorption

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass Finset Filling RankTwoForms.ValuedField
open RankTwoForms hiding window
open Filter hiding curry
open Function (curry)
open Sections (Acting)
open Lifting (Nets Scheme)
open Lifting.Nets (window inc)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {S : Bool → Set Site} {q : Bool → ℕ} [∀ c, NeZero (q c)]
  {Z : Bool → Y.Pt → Bool} {A : ∀ c, Acting (S c) (q c) Y (Z c)} {P : Board K} {e E F : ℝ × ℝ} {N : Deg} {θ r : ℝ} {X : Deg → Deg → K.Mod Unit}
set_option linter.unusedSectionVars false

section
variable {R J : Type} [Ring R] [Algebra ℚ R] {D : Lifting.Degrees R J} {ρ : Lifting.Rep (Data.lin K) D fun _ => Unit} {M M' : ρ.Pair}

theorem rank_sum_hom {ι : Type} [Fintype ι] {φ : ι → _} (u : ∀ i, M.Sends M' (φ i)) (d) : RamanujanBound.rank ((∑ i, (u i).hom).app d) = len ((∑ i, φ i d).image (M.top d)) (M'.bot d) := by
  have h : Subquot.Maps (M.piece d) (M'.piece d) (∑ i, φ i d) := by
    constructor <;> intro x m <;> rw [Lin.Map.sum_apply]; exacts [sum_mem fun i _ => ((u i).maps d).1 x m, sum_mem fun i _ => ((u i).maps d).2 x m]
  refine .trans (congrArg RamanujanBound.rank (Subquot.Arrow.ext fun x m => ⟨_, ?_, h.rel m⟩)) h.rank
  generalize (univ : Finset ι) = s
  induction s using cons_induction with
  | empty => simpa using! Subquot.zero_rel (F := M'.piece d) m
  | cons i s _ ih => rw [sum_cons, sum_cons]; erw [Lin.Map.add_apply]; exact Subquot.add_rel (((u i).maps d).rel m) ih

open CategoryTheory in
theorem _root_.SteinbergForms.Lifting.Rep.Pair.Sends.comp_eq_zero {φ a b s} (u : M.Sends M' φ) (m : s ∈ D.hom a b) (l : (ρ.act a b s).image ((φ a).image (M.top a)) ≤ M'.bot b) :
    u.hom.app a ≫ M'.mod.act a b s = 0 := Subquot.eq_zero_iff'.2 fun x h => (Subquot.ker_iff (Subquot.comp_rel ((u.maps a).rel h) ((M'.maps m).rel ((u.maps a).1 x h)))).2
  (l (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨x, h, rfl⟩, rfl⟩))

end

theorem ScaledJetEmbedding.ideal_le (B : ScaledJetEmbedding A) {c i d s} {u : SideOperator K} {M T} (m : s ∈ (Scheme.parts B.cut c).ideal i d) (h : ∀ b f, inc c b + f = d → ∀ t ∈ (B.cut c).parts.ideal i b,
    ∀ o ∈ (Nets.pi B.factor).sec f, (B.action c t * B.ρ o * u).act M ≤ T) : (B.ρ s * u).act M ≤ T :=
  one_smul ℚ s ▸ Nets.pi.ideal_le (V := ⟨⟨⟨{s | ∀ r : ℚ, (B.ρ (r • s) * u).act M ≤ T}, fun a b r => by rw [smul_add, map_add, add_mul]; exact (act_add_le ..).trans (sup_le (a r) (b r))⟩,
    by simp⟩, fun x s a r => mul_smul r x s ▸ a _⟩) (fun b f e t m o x r => by rw [← mul_smul_comm, map_mul, ρ_single]; exact h b f e t m _ (Submodule.smul_mem _ r x)) m 1

structure ScaledJetEmbedding.Serves (B : ScaledJetEmbedding A) (c : Bool) (W : P.LeftSideLatticeData e E N) (g : Bool → SideOperator K) (θ : ℝ) : Prop where
  mem {d : Deg} {s : (B.factor c).B} : s ∈ (B.factor c).sec d → B.action c s ∈ W.L d
  comm (i c : Bool) (s : (B.factor c).B) : Commute (g i) (B.action c s)
  kills {i : Bool} {d : Deg} {s : (B.factor c).B} : s ∈ (B.cut c).parts.ideal i d → ∃ u ∈ W.L (d + 1), ∀ M, (B.action c s * g i).act M = twist θ (u.act M)
  regular (a : Deg) (i : Fin 2) : a + Pi.single i n ≤ N + N → koszul θ (B.action c <| (B.factor c).x i ·) (fun I => W.M (a + Pi.single i #I, 0)) ≤ 0

theorem ScaledJetEmbedding.Serves.koszul_le {B : ScaledJetEmbedding A} {c g a b i} {W : P.LeftSideLatticeData e E N} (s : B.Serves c W g θ) (h : W.Good F X) (p : θ ∈ Set.Icc 0 1)
    (u : ∀ c ≤ N + N, freeRk (W.M (c, 0)) + 2 * F.2 ≤ r) (l : a + Pi.single i n ≤ N) (k : b ≤ N) :
    koszul θ (B.action c <| (B.factor c).x i ·) (fun I => X (a + Pi.single i #I) b) ≤ 2 ^ n * (4 * F.1 * r + 6 * F.2) := by
  obtain ⟨G, keeps, j⟩ := h.side k
  have le (I : Finset (Fin n)) : a + Pi.single i #I ≤ N := l.trans' (by simpa using card_finset_fin_le I)
  refine (Diagonal.koszul_le (fun I => j (le I)) (fun _ => ((W.le _).trans (lat_le_ball _)).within) (fun I => u _ (add_le_add (le I) k)) p fun I x m => ?_).trans
    (add_le_of_nonpos_left (by simpa only [add_right_comm a b] using s.regular (a + b) i (add_right_comm a _ b ▸ add_le_add l k)))
  have o := s.mem ((B.factor c).x_mem i x)
  rw [← card_erase_add_one m, Pi.single_add, ← add_assoc]
  exact ⟨add_right_comm _ b (Pi.single i 1) ▸ ((W.ops (W.le_L o)).2 ..).2, h.keeps o .., keeps o _⟩

set_option maxHeartbeats 400000 in
variable (A) in
theorem eventually_count : ∀ᶠ V in atTop, ∃ c > (0 : ℝ), ∀ (B : ScaledJetEmbedding A) {P : Board K} {e E F θ r δ X μ} {p : Bool → Bool → ℝ} {v : Deg → ℝ}, letI N : Deg := fun _ => V + n + 2
    ∀ {W : P.LeftSideLatticeData e E N} {W' : P.swap.LeftSideLatticeData e E N} (L : W.Labels θ fun i j c => p i j * v c + δ) (L' : W'.Labels θ μ), W.Good F X → (W'.Good F fun b a => X a b) →
    B.Serves true W L.g θ → B.Serves false W' L'.g θ → (∀ i j, Commute (L.g i) (L'.g j)) → (∀ j c, μ j (!j) c = 0) → ∑ i, ∑ j, p i j = 1 →
    (∀ a ≤ N, ∀ b ≤ N, ∀ i, letI R := agree (P.z (a + 1, 0) (b + 1, 0)) (P.w (a, 0) (b, 0)) (P.w (a, 0) (b, 0)); Near E (sub (R (L.p i) (L'.p i))) (sub (R (L.q i) (L'.q i)))) →
    (∀ c ≤ N + N, |freeRk (W.M (c, 0)) - v c| ≤ δ ∧ freeRk (W.M (c, 0)) + 2 * F.2 ≤ r ∧ freeRk (W'.M (c, 0)) + 2 * F.2 ≤ r) → θ ∈ Set.Ioc 0 1 → E ≤ F → F.1 * r ≤ θ * δ → F.2 ≤ θ * δ →
    B.Holds V (fun d => P.w (curry d true, 0) (curry d false, 0)) (fun d => P.z (curry d true, 0) (curry d false, 0))
      (p true true * Lifting.beta n (q true) fun a => Lifting.beta n (q false) fun b => v (a + b)) (c * δ) := by
  obtain ⟨V₀, c, pos, split⟩ := Nets.Functional.exists_split Bool (Bool × Fin 2) n (Scheme.bound n q)
  filter_upwards [eventually_ge_atTop V₀, Nets.piSides_le (Scheme.width n <| q ·) fun i _ => Lifting.beta n (q i)] with V big sides
  replace sides (f) : |Scheme.betaSides n q (fun _ => true) f| ≤ V * ∑ b ∈ window _ V, |f b| := by rw [Scheme.betaSides, ite_eq_left fun _ => rfl]; exact sides (fun _ => true) f
  refine ⟨c * (175 + 10 * 2 ^ n) + V * (#(window (Bool × Fin 2) V) * 168) + #(window (Bool × Fin 2) V) * (4 * (10 * 2 ^ n)), by positivity,
    fun B P e E F θ r δ X μ p v W W' L L' h k s s' apart zero sum slide rank ⟨θ₀, θ₁⟩ EF small tiny => ?_⟩
  have kept (t : Deg → Deg) (add : ∀ a d, t (a + d) = t a + d) {N} : Kept B.ρ N fun d => X (t (curry d true)) (t (curry d false)) := B.each_ρ ▸
    B.kept_two true (X := fun a b => X (t a) (t b)) (fun _ _ m _ _ => by rw [each_unit, add]; exact h.keeps (s.mem m) ..) fun _ _ m _ _ => by rw [each_unit, add]; exact k.keeps (s'.mem m) ..
  have kX : Kept B.ρ (V + n) fun d => X (curry d true) (curry d false) := kept id fun _ _ => rfl
  have kT := kept (· + 1 + 1) (N := V + n) fun _ _ => by abel
  have le {d} (m : d ∈ window (Bool × Fin 2) (V + n)) (c) : curry d c + (1 + 1) ≤ fun _ => V + n + 2 := fun i => by simpa using Nets.mem_window.1 m (c, i)
  have lt {d} (m) (c) := le_of_add_le_left (le (d := d) m c)
  have up (a b) : X a b ≤ X (a + 1) b := (act_one _).ge.trans (h.keeps (L.one 1) a b)
  have up' (a b) : X a b ≤ X a (b + 1) := (act_one _).ge.trans (k.keeps (L'.one 1) b a)
  have comm (i j t) : Commute (L.g i * L'.g j) (B.ρ t) := by
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r t =>
      change Commute _ (B.ρ (r • Nets.pi.pure B.factor t))
      rw [← smul_one_mul, ← map_one (Nets.pi.single B.factor true), ← map_smul, Nets.pi.single_eq, ← map_mul, B.ρ_pure true]
      exact ((s.comm ..).mul_left (s'.comm ..)).mul_right ((s.comm ..).mul_left (s'.comm ..))
    | add _ _ a b => exact (map_add B.ρ ..).symm.subst (motive := Commute _) (a.add_right b)
  have top (i j d) : (L.g i * L'.g j).act (cap (V + n) (fun d => X (curry d true) (curry d false)) d) ≤ cap (V + n) (fun d => X (curry d true + 1 + 1) (curry d false + 1 + 1)) d := by
    unfold cap; split; swap; exact le_top
    grw [act_mul, k.keeps (L'.mem j).1, h.keeps (L.mem i).1]; exact (up ..).trans (up' ..)
  have u (i : Bool → Bool) : (plainCut kX.stable θ₀.le).Sends (plainCut kT.stable θ₀.le) _ := (Lifting.Rep.Commutes.map (R := plainRep B.ρ) (R' := plainRep B.ρ)
    (φ := fun _ => L.g (i true) * L'.g (i false)) (X := ⊤) (fun _ _ s x _ _ => congr($(Commute.eq (comm (i true) (i false) s)) x)) sub).mono (fun _ => by simp) |>.sends
      (top _ _) fun a => (act_twist ..).trans_le (twist_le_twist le_rfl (top ..))
  have four {M : Type} [AddCommMonoid M] (f : Bool → Bool → M) : ∑ i : Bool → Bool, f (i true) (i false) = ∑ i, ∑ j, f i j := by
    rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv ((Equiv.boolArrowEquivProd _).trans (.prodComm ..)) _ _ fun _ => rfl
  let R (d i j) := len ((L.g i * L'.g j).act (X (curry d true) (curry d false))) (twist θ (X (curry d true + 1 + 1) (curry d false + 1 + 1)))
  have eq {d} (m : d ∈ window _ (V + n)) (i) : RamanujanBound.rank ((u i).hom.app d) = R d (i true) (i false) := by rw [(u i).rank_hom]; simp only [cap_eq m]; rfl
  obtain ⟨_, -, j⟩ := h.side le_rfl
  obtain ⟨f₁, f₂⟩ : 0 ≤ F.1 ∧ 0 ≤ F.2 := (j le_rfl).fst.pos
  have r₀ : 0 ≤ r := by linarith only [(rank _ le_rfl).2.1, f₂, freeRk_nonneg (W.M ((fun _ => V + n + 2) + fun _ => V + n + 2, 0))]
  have z := f₂.trans tiny
  have bounds {d} (m : d ∈ window _ (V + n)) : letI x := size θ (X (curry d true) (curry d false)); |x - θ * v (curry d true + curry d false)| ≤ 3 * (θ * δ) ∧
      x ≤ RamanujanBound.rank ((∑ i, (u i).hom).app d) + 36 * (θ * δ) ∧ ∀ i j, R d i j ≤ p i j * (θ * v (curry d true + curry d false)) + 43 * (θ * δ) := by
    obtain ⟨a, b, -⟩ := rank _ (add_le_add (lt m true) (lt m false))
    have c := h.rank (lt m true) (lt m false)
    have x : freeRk (X (curry d true) (curry d false)) ≤ r := by linarith only [b, (abs_le.1 c).2]
    have e₁ := mul_le_mul_of_nonneg_right EF.1 r₀; have e₂ := mul_le_mul_of_nonneg_left EF.2 θ₀.le; have e₃ := mul_le_of_le_one_left f₂ θ₁
    refine ⟨by grw [size_eq_mul θ₀.le, ← mul_sub, abs_mul, abs_of_pos θ₀, (abs_sub_le ..).trans (add_le_add c a)]; linarith only [e₃, tiny], ?_, fun i j => ?_⟩
    · have := h.lower k L L' (le m true) (le m false) θ₀.le x
      rw [rank_sum_hom u]; simp only [cap_eq m, ← Hom.onMap_sum, four (L.g · * L'.g ·), ← sum_mul_sum]; simp only [Fintype.sum_bool]
      exact this.trans (add_le_add le_rfl (by linarith only [e₁, e₂, e₃, small, tiny]))
    have := (h.upper k L L' (le m true) (le m false) (slide _ (lt m _) _ (lt m _)) apart θ₀.le i j (zero ..)).len_le (r := r) θ₀.le (x.trans' (by
      simpa only [act_twist, size_eq_mul zero_le_one, one_mul] using len_act_le (L.g i * L'.g j) _ _ (within_twist 1 (X (curry d true) (curry d false)))))
    rw [out, sup_eq_left.2 (twist_le_twist le_rfl (by simpa only [cap_eq m] using top i j d))] at this
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
    exact this.trans (by linarith only [e₁, e₂, e₃, small, tiny])
  have reg {d} (m : d ∈ window _ V) (i) : (kX.mod θ₀).homology (d + Pi.single i ·) ((Nets.pi B.factor).x i) ≤ 10 * 2 ^ n * (θ * δ) := by
    have l (c i) : curry d c + Pi.single i n ≤ fun _ => V + n + 2 := fun j => by have := Nets.mem_window.1 m (c, j); simp [Pi.single_apply]; split <;> omega
    have e (c b : Bool) (i : Fin 2) (j : ℕ) : curry (d + Pi.single (c, i) j) b = if b = c then curry d b + Pi.single i j else curry d b := by ext; split <;> simp [*, Pi.single_apply]
    refine (homology_plain _ _ (Nets.isChain ..)).trans_le (le_trans (b := 2 ^ n * (4 * F.1 * r + 6 * F.2)) ?_ (by grw [mul_assoc 4, small, tiny]; linarith only))
    obtain ⟨_ | _, i⟩ := i <;> simp only [Nets.pi.x_eq, B.ρ_single, cap_eq (window_card m _ _), e, ↓reduceIte, reduceCtorEq]
    exacts [s'.koszul_le k ⟨θ₀.le, θ₁⟩ (rank · · |>.2.2) (l _ _) (le_of_add_le_left (l _ i)), s.koszul_le h ⟨θ₀.le, θ₁⟩ (rank · · |>.2.1) (l _ _) (le_of_add_le_left (l _ i))]
  simp only [Fintype.sum_bool] at sum
  have num := split (Scheme.number B.cut) (u · |>.hom) ((175 + 10 * 2 ^ n) * (θ * δ)) ((Shrinks.small (B.each_ρ ▸ B.shrinks Unit)).tors fun _ => le_rfl) (fun i c a d t m => by
    refine (u i).comp_eq_zero (Lifting.Forms.mem_hom (((Scheme.parts B.cut c).isIdeal _).le _ m)) ?_
    change (B.ρ t).act (Lin.Map.act _ (cap _ _ a)) ≤ twist θ (cap _ _ (a + d))
    by_cases w : a + d ∈ window _ (V + n); swap; simp [cap, w]
    rw [cap_eq w, cap_eq (window_left w), ← act_mul]
    refine B.ideal_le m fun b f e t m o x => ?_
    rw [mul_assoc, ← comm, ← mul_assoc, act_mul]
    refine (act_mono _ (kX f o x a (window_left (d := inc c b) (by rwa [add_assoc, add_comm f, e])))).trans ?_
    have k' (j) : curry (a + d) j = curry (a + f) j + if j = c then b else 0 := by subst e; ext; split <;> simp [Nets.inc_apply, *]; omega
    cases c <;> simp only [k', ↓reduceIte, reduceCtorEq, add_zero]
    · obtain ⟨u, m, e⟩ := s'.kills m
      grw [Commute.eq (apart ..), ← mul_assoc, act_mul, e, h.keeps (L.mem _).1, k.keeps m, ← add_assoc]; exact twist_le_twist le_rfl ((up ..).trans (up' ..))
    obtain ⟨u, m, e⟩ := s.kills m
    grw [← mul_assoc, act_mul, e, k.keeps (L'.mem _).1, h.keeps m, ← add_assoc]; exact twist_le_twist le_rfl ((up ..).trans (up' ..)))
    (fun d m => by
      replace m : d ∈ window _ (V + n) := Nets.mem_window.2 fun i => (Nets.mem_window.1 m i).trans (by omega)
      obtain ⟨a, b, c⟩ := bounds m
      simp only [Lifting.Rep.Pair.len_mod, cap_eq m, eq m, four (R d), Fintype.sum_bool, Subquot.gap_eq_len, abs_le] at a ⊢
      have : 0 ≤ 2 ^ n * (θ * δ) := by positivity
      constructor <;> linarith only [a.1, b, c true true, c true false, c false true, c false false, congr($sum * (θ * v (curry d true + curry d false))), z, this])
    fun d m i => (reg (Nets.mem_window.2 fun i => (Nets.mem_window.1 m i).trans big) i).trans (by linarith only [z])
  rw [sum_eq_single (fun _ => true) (fun i _ ne => by rw [Scheme.betaSides, ite_eq_right (ne <| funext ·)]; rfl) (by simp)] at num
  have close := (sides ((fun d => RamanujanBound.rank ((u fun _ => true).hom.app d)) - (θ * p true true) • fun d => v (curry d true + curry d false))).trans <|
    mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (168 * (θ * δ)) fun d m => by
      replace m : d ∈ window _ (V + n) := Nets.mem_window.2 fun i => le_add_right (Nets.mem_window.1 m i)
      obtain ⟨a, b, c⟩ := bounds m
      grw [Lifting.Degrees.Mod.sum_app, RamanujanBound.rank_sum_le] at b
      replace b := b.trans_eq (congrArg (· + _) ((sum_congr rfl fun i _ => eq m i).trans (four (R d))))
      rw [Pi.sub_apply, eq m fun _ => true]; simp only [Fintype.sum_bool, abs_le, Pi.smul_apply, smul_eq_mul] at a b ⊢
      constructor <;> linarith only [a.1, b, c true true, c true false, c false true, c false false, congr($sum * (θ * v (curry d true + curry d false))), z]) V.cast_nonneg
  rw [map_sub, map_smul, betaSides_bool q fun d => v _] at close
  simp only [show ∀ a b : Deg, curry (inc true a + inc false b) true + curry (inc true a + inc false b) false = a + b by intros; ext; simp [Nets.inc_apply], smul_eq_mul, nsmul_eq_mul] at close
  obtain ⟨_, _, icc⟩ := h.bounds
  refine ⟨_, θ, kX, θ₀, fun d _ => ⟨((icc ..).2.within.span_le.trans_eq Board.span_plain).antisymm (Board.span_plain.ge.trans (icc ..).1.within.span_le), Board.core_eq (icc ..)⟩, ?_, ?_⟩
  · have : 0 ≤ #(window (Bool × Fin 2) V) * 2 ^ n * (θ * δ) := by positivity
    rw [abs_le] at num close ⊢; constructor <;> linarith only [num.1, num.2, close.1, close.2, this]
  have : 0 ≤ (c * (175 + 10 * 2 ^ n) + V * (#(window (Bool × Fin 2) V) * 168)) * (θ * δ) := by positivity
  refine (sum_le_sum fun d m => sum_le_sum fun i _ => reg m i).trans ?_
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; push_cast; linarith only [this]

end SteinbergForms.Crossing.Diagonal
