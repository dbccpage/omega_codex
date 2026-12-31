import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Limits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GradedGenerators
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Metric

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open FilledFibreForms

variable {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {J A ι : Type} [Fintype J] [Countable A] [Finite ι]

namespace FilledFibreForms
theorem exists_act_ball {M : K.Mod ι} (w : M ≲ ball 0) : ∃ X : K.Map ι ι, X.act (ball 0) = M := by
  obtain ⟨a, -, h, -⟩ := exists_act_lat_off (M := M) Set.countable_empty (by simp)
  obtain ⟨e, -, -, k⟩ := exists_proj_act (ball 0) (span M)
  exact ⟨a.comp e, by rw [act_comp, k, inf_comm]; exact h⟩

theorem exists_countable_inf {α : Type*} (N : α → K.Mod ι) : ∃ s : Set α, s.Countable ∧ ∀ M, M ≲ ball 0 → (∀ a ∈ s, M ≤ N a) → ∀ a, M ≤ N a := by
  let f (j k : ℕ) (u : Finset α) := len (u.inf N ⊓ ball (-j)) (ball k)
  have b (j k) : BddBelow (Set.range (f j k)) := ⟨0, Set.forall_mem_range.2 fun _ => len_nonneg ..⟩
  choose u h using fun j k m : ℕ => exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf (f j k)) (Nat.one_div_pos_of_nat (n := m)))
  refine ⟨⋃ (j) (k) (m), u j k m, by simp [Finset.countable_toSet], fun M w l a => le_of_forall_le_sup_ball fun t => ?_⟩
  obtain ⟨s, ms⟩ := within_ball_iff.1 w
  obtain ⟨j, hj⟩ := exists_nat_ge (-s)
  obtain ⟨k, hk⟩ := exists_nat_ge t
  refine le_trans (le_of_len (Z := N a ⊔ ball k) (by within) (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun m => ?_)) (by gcongr)
  classical
  have p := ciInf_le (b j k) (insert a (u j k m))
  have q := len_eq_of_le_left (inf_le_right (a := N a) (b := (u j k m).inf N ⊓ ball (-j))) (ball k)
  have r : len M (N a ⊔ ball k) ≤ len ((u j k m).inf N ⊓ ball (-j)) (N a ⊓ ((u j k m).inf N ⊓ ball (-j)) ⊔ ball k) :=
    len_mono (le_inf (Finset.le_inf fun x i => l x (by simp only [Set.mem_iUnion]; exact ⟨j, k, m, i⟩)) (ms.trans (ball_le_ball (neg_le.1 hj))))
      (sup_le_sup_right inf_le_left _)
  have h := h j k m
  simp only [f, Finset.inf_insert, inf_assoc] at p h; linarith
end FilledFibreForms

namespace Frames
variable [SteinbergRankThree.Datum] {Y : Frames n K} {D : J → Divisor n}

def rowImage (F : Divisor n) (c : J → Y.Pt → Bop K) (X : ∀ j, K.Map ι (Fin (Y.dim (D j)))) : K.Mod (Fin (Y.dim F)) :=
  (∑ j, (Y.act (D j) F (c j)).comp (X j)).act (ball 0)

namespace Vertex
variable (v : Y.Vertex)

theorem tendsto_len_div {D B} (w : B ≲ v.lattice D) : Tendsto (fun θ => len B (twist θ (v.lattice D)) / θ) atTop (𝓝 (rk (span B))) := by
  have j := v.jet_within (t := 0) D w
  convert tendsto_len_div_atTop (twist (v.height D) ((v.jet D D).act B)) using 2
  · rw [v.len_eq_jet _ w, len_twist_left .., twist_ball, neg_add_eq_sub]
  · rw [span_twist, span_act, v.rk_jet (by simpa using w.span_le)]

theorem rk_le_of_len {D B a} (l : B ≤ v.lattice D) (h : ∀ θ, len B (twist θ (v.lattice D)) ≤ rk (Y.frame D) * v.depth D θ a) :
    rk (span B) ≤ rk (Y.frame D) * v.rank a :=
  le_of_tendsto (v.tendsto_len_div l.within) <| (eventually_gt_atTop 0).mono fun θ p => (div_le_iff₀ p).2 <|
    (h θ).trans ((mul_le_mul_of_nonneg_left (v.length_le (by linarith) a) (rk_nonneg _)).trans_eq (by ring))

variable [v.Good] {F : A → Divisor n} (X : ∀ j, K.Map ι (Fin (Y.dim (D j)))) {c : A → J → Y.Pt → Bop K} (x : ∀ j, (X j).act (ball 0) ≤ v.lattice (D j))
include x

private theorem exists_of_integral (h : ∀ i j, v.Integral (F i - D j) (c i j) ∧ Off Y.sites (c i j)) :
    ∃ s : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (s j) ∧ Off Y.sites (s j)) ∧ ∀ i, rowImage (F i) (c i) X ≤ v.lattice (F i) ∧ ∀ θ,
      (rowImage (F i) (c i) X ≤ twist θ (v.lattice (F i)) → v.Vanishes (F i) θ (∑ j, c i j * s j)) ∧
        len (rowImage (F i) (c i) X) (twist θ (v.lattice (F i))) ≤ rk (Y.frame (F i)) * v.depth (F i) θ (∑ j, c i j * s j) := by
  have := v.neZero
  have le (i) : rowImage (F i) (c i) X ≤ v.lattice (F i) :=
    Finset.sum_induction _ (fun f : K.Map _ _ => f.act (ball 0) ≤ _) (fun f g a b => (act_add_le f g _).trans (sup_le a b)) (by simp)
      fun j _ => by grw [act_comp, x, v.act_le_lattice (h i j).1 (h i j).2]
  classical
  obtain ⟨s, hs, k⟩ := v.exists_of_near (A := A × {q : ℚ // 0 < q}) (D := D) 0 (c := (c ·.1)) (f := fun _ => 0) (fun i => -v.height (F i.1))
    (fun i => i.2.1 - v.height (F i.1)) (fun i d => max (len (rowImage (F i.1) (c i.1) X) (twist i.2.1 (v.lattice _)) - rk (Y.frame (F i.1)) * d)
      ((if rowImage (F i.1) (c i.1) X ≤ twist i.2.1 (v.lattice _) then rk (Y.frame (.std n 1)) else 0) * d)) Y.countable
    (fun i j => ⟨_, (h _ j).1.1⟩) (fun _ => zero_mem _) (by fun_prop) fun u δ d => by
      obtain ⟨s, hs, k⟩ := Good.sections (v := v) (A := u) (F := (F ·.1.1)) (E := fun _ => .std n 1) (c := (c ·.1.1)) (θ := (·.1.2.1)) d
        (fun a => Rat.cast_pos.2 a.1.2.2) Set.countable_empty x fun a => h _
      refine ⟨0, 1, s, by simpa using d.le, by simp [List.Integral.one], by simpa using hs, by simp [v.depth_one, d.le], fun i m => ?_⟩
      simp only [zero_mul, sub_zero]
      refine max_le (sub_le_iff_le_add'.2 (k ⟨i, m⟩).1) ?_
      split_ifs with l
      · refine ((k ⟨i, m⟩).2 _ (twist_le _ (Rat.cast_nonneg.2 i.2.2.le)) fun r p o => (act_mono _ l).trans ?_).trans (by simp)
        simpa using v.act_le_lattice (by simpa using p) o.left
      · simpa using d.le
  simp only [sub_zero, max_le_iff, sub_nonpos] at k
  refine ⟨s, hs, fun i => ⟨le i, fun θ => ⟨fun l => ?_, ?_⟩⟩⟩
  · have m : v.Integral (F i) (∑ j, c i j * s j) := .sum fun j _ => (h i j).1.mul (hs j).1
    obtain p | p := le_or_gt θ 0; · exact m.vanishes.mono p
    refine v.vanishes_of_depth m (_root_.le_of_forall_pos_le_add fun δ d => ?_)
    obtain ⟨q, a, b⟩ := exists_rat_btwn (max_lt p (sub_lt_self θ d))
    rw [max_lt_iff] at a
    have := (k (i, ⟨q, Rat.cast_pos.1 a.1⟩)).2
    rw [ite_eq_left (l.trans (twist_le_twist b.le le_rfl))] at this
    exact (v.depth_le_add _ θ q _).trans (add_le_add (nonpos_of_mul_nonpos_right this (Y.rk_frame_pos Divisor.ample_std)) (abs_le.2 (by constructor <;> linarith)))
  · refine Rat.denseRange_cast.induction_on θ (isClosed_le (continuous_len continuous_const (by fun_prop) fun _ => by within [le i]) (by fun_prop)) fun q => ?_
    obtain p | p := le_or_gt q 0
    · exact (len_of_le ((le i).trans (le_twist _ (Rat.cast_nonpos.2 p)))).trans_le (mul_nonneg (rk_nonneg _) (v.length_nonneg ..))
    · exact (k (i, ⟨q, p⟩)).1

theorem exists_forms (h : ∀ i j, Y.Acts (D j) (F i) (c i j)) :
    ∃ s : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (s j) ∧ Off Y.sites (s j)) ∧ ∀ i,
      let B := (∑ j, (Y.act (D j) (F i) (c i j)).comp (X j)).act (ball 0)
      (∀ t, B ≤ twist t (v.lattice (F i)) → v.Vanishes (F i) t (∑ j, c i j * s j)) ∧ rk (span B) ≤ rk (Y.frame (F i)) * v.rank (∑ j, c i j * s j) ∧
        ∀ θ, B ≤ v.lattice (F i) → len B (twist θ (v.lattice (F i))) ≤ rk (Y.frame (F i)) * v.depth (F i) θ (∑ j, c i j * s j) := by
  choose r pos int using fun i => ((eventually_ge_atTop 0).and (eventually_all.2 fun j => v.eventually_integral (h i j).1)).exists
  obtain ⟨s, hs, k⟩ := exists_of_integral v X x fun i j => ⟨int i j, ((h i j).acts_power_mul _).2⟩
  refine ⟨s, hs, fun i => ?_⟩
  intro B
  have e : rowImage (F i) (fun j => pw (r i) * c i j) X = twist (r i) B := by
    rw [← act_scalarMap, ← act_comp, rowImage]; congr 1; ext1; simp [(h i _).act_power_mul]
  have k := k i
  simp only [e, mul_assoc, ← Finset.mul_sum] at k
  have z (t) (l : B ≤ twist t (v.lattice (F i))) : v.Vanishes (F i) t (∑ j, c i j * s j) :=
    ((k.2 (r i + t)).1 (by rwa [← twist_twist, twist_le_twist_iff])).vanishes_of_power_mul (sum_mem fun j _ => Y.mul_mem' (h i j).1 (hs j).1.1)
  refine ⟨z, by simpa only [span_twist, v.rank_power_mul₂] using v.rk_le_of_len k.1 fun θ => (k.2 θ).2, fun θ l => ?_⟩
  have := (k.2 (r i + θ)).2
  rwa [← twist_twist, len_twist .., List.depth, v.length_power_mul, add_sub_assoc, add_sub_cancel_left,
    (z 0 (by simpa using l)).integral.length_eq (sub_le_self _ (pos i))] at this

theorem exists_forms_all (h : ∀ i j, Y.Acts (D j) (F i) (c i j)) :
    ∃ s : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (s j) ∧ Off Y.sites (s j)) ∧
      (∀ {E b t}, (∀ j, Y.Acts (D j) E (b j)) → rowImage E b X ≤ twist t (v.lattice E) → v.Vanishes E t (∑ j, b j * s j)) ∧
        ∀ i θ, rowImage (F i) (c i) X ≤ v.lattice (F i) →
          len (rowImage (F i) (c i) X) (twist θ (v.lattice (F i))) ≤ rk (Y.frame (F i)) * v.depth (F i) θ (∑ j, c i j * s j) := by
  let R := {ρ : Divisor n × (J → Y.Pt → Bop K) × ℝ // (∀ j, Y.Acts (D j) ρ.1 (ρ.2.1 j)) ∧ rowImage ρ.1 ρ.2.1 X ≤ twist ρ.2.2 (v.lattice ρ.1)}
  obtain ⟨u, cu, all⟩ := exists_countable_inf fun ρ : R =>
    (Lin.Map.cotuple fun j => Bop.val (v.value (ρ.1.2.1 j))).submodulePreimage (ball (ρ.1.2.2 - v.height ρ.1.1))
  have := cu.to_subtype
  obtain ⟨s, hs, k⟩ := v.exists_forms (A := A ⊕ u) (F := Sum.elim F (·.1.1.1)) (c := Sum.elim c (·.1.1.2.1)) X x (Sum.rec h (·.1.2.1))
  let f := Lin.Map.tuple fun j => Bop.val (v.value (s j))
  have key (ρ : R) : v.Vanishes ρ.1.1 ρ.1.2.2 (∑ j, ρ.1.2.1 j * s j) ↔
      f.act (ball 0) ≤ (Lin.Map.cotuple fun j => Bop.val (v.value (ρ.1.2.1 j))).submodulePreimage (ball (ρ.1.2.2 - v.height ρ.1.1)) := by
    have m (j) : ρ.1.2.1 j * s j ∈ Y.forms ρ.1.1 := Y.mul_mem' (ρ.2.1 j).1 (hs j).1.1
    have o (j) := (ρ.2.1 j).2.mul (hs j).2
    rw [v.vanishes_iff_value (sum_mem fun j _ => m j) (.sum fun j _ => o j), ← act_le_iff, ← act_comp, v.value_sum m o, Bop.lattice]
    congr! 2; ext; simp [f, fun j => v.value_mul (ρ.2.1 j).1 (hs j).1.1 (ρ.2.1 j).2 (hs j).2]
  refine ⟨s, hs, fun {E b t} a l => (key ⟨(E, b, t), a, l⟩).2 (all _ ?_ (fun ρ m => (key ρ).1 ((k (.inr ⟨ρ, m⟩)).1 _ ρ.2.2)) _), fun i => (k (.inl i)).2.2⟩
  refine LE.le.trans_within (Y := .pi fun j => (v.value (s j)).lattice) ?_ (pi_ball (K := K) (ι := Unit) (α := J) 0 ▸ Within.pi fun _ => Bop.lattice_within _)
  have : f = (Lin.Map.pi fun j => Bop.val (v.value (s j))).comp (.ofMat (.pull Prod.snd)) := by ext; simp [f]
  grw [this, act_comp, act_ofMat, map_ball_le, ← pi_ball, act_pi]; rfl

omit x in
theorem exists_form {D B} (l : B ≤ v.lattice D) : ∃ s, v.Integral D s ∧ Off Y.sites s ∧ rk (span B) ≤ rk (Y.frame D) * v.rank s ∧
    (∀ θ, len B (twist θ (v.lattice D)) ≤ rk (Y.frame D) * v.depth D θ s) ∧
      ∀ {F c t}, Y.Acts D F c → (Y.act D F c).act B ≤ twist t (v.lattice F) → v.Vanishes F t (c * s) := by
  obtain ⟨X, rfl⟩ := exists_act_ball (l.trans_within (v.bounded D))
  obtain ⟨s, hs, a, b⟩ := v.exists_forms_all (A := Unit) (D := fun _ : Unit => D) (fun _ => X) (fun _ => l) fun _ _ => .one (le_refl D)
  simp only [rowImage, Fintype.sum_unique, act_comp, one_mul, Y.act_self (l.trans inf_le_left)] at a b
  exact ⟨s (), (hs _).1, (hs _).2, v.rk_le_of_len l (b () · l), (b () · l), fun {F c t} h => a (b := fun _ => c) fun _ => h⟩

omit x in
theorem exists_form_near {D F B c} (l : B ≤ v.lattice D) (h : Y.Acts D F c) (t) : ∃ s, v.Integral D s ∧ Off Y.sites s ∧ v.Vanishes F t (c * s) ∧
    ∀ θ, len B (twist θ (v.lattice D)) ≤ rk (Y.frame D) * v.depth D θ s + len ((Y.act D F c).act B) (twist t (v.lattice F)) := by
  obtain ⟨s, i, o, -, a, b⟩ := v.exists_form (inf_le_of_left_le (b := (Y.act D F c).submodulePreimage (twist t (v.lattice F))) l)
  have w := within_twist_iff (t := t).2 ((act_mono _ l).trans_within (v.act_within h))
  have : B ≲ (Y.act D F c).submodulePreimage (twist t (v.lattice F)) := w.imp fun _ k => by rwa [← act_le_iff, act_twist]
  refine ⟨s, i, o, b h (act_le_iff.2 inf_le_right), fun θ => ?_⟩
  grw [len_triangle B (B ⊓ (Y.act D F c).submodulePreimage (twist t (v.lattice F))) _, a, len_inf, len_act_eq _ _ _ w, add_comm]

omit x in
theorem exists_full {D} {S : Set Site} (p : Ample D) (c : S.Countable) : ∃ s, v.Integral D s ∧ Off S s ∧ ∀ θ ≥ 0, θ ≤ v.depth D θ s := by
  obtain ⟨s, i, -, -, h, -⟩ := v.exists_form (le_refl (v.lattice D))
  obtain ⟨g, o⟩ := Y.exists_off c i.1
  refine ⟨_, i.perm g, o, fun θ t => le_of_mul_le_mul_left ?_ (Y.rk_frame_pos p)⟩
  grw [v.depth_perm, ← h, len_twist_self _ t (v.bounded D), v.span_lattice, mul_comm]
end Vertex
end Frames

end SteinbergForms.Filling
