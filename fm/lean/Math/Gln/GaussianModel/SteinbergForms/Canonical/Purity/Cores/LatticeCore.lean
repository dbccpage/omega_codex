import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Germs
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.LinearSystems
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding
import Mathlib.Algebra.Group.Submonoid.Units

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open HodgeMetricFramesVote (ev)

set_option linter.unusedSectionVars false

theorem exists_halves (ℓ : Finset ℕ → ℝ) (p : ∀ I, 0 ≤ ℓ I) {δ : ℝ} (k : ℕ) (S : Finset ℕ) (card : S.card = 2 ^ k) (lt : ℓ S < k * δ) :
    ∃ I J, I ∪ J ⊆ S ∧ I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ ℓ (I ∪ J) ≤ ℓ I + δ ∧ ℓ (I ∪ J) ≤ ℓ J + δ := by
  induction k generalizing S with
  | zero => grind
  | succ k ih =>
    obtain ⟨I, l, a⟩ := S.exists_subset_card_eq (n := 2 ^ k) (by omega)
    have b : (S \ I).card = 2 ^ k := by grind
    push_cast at lt
    by_cases! x : ℓ I < k * δ; · exact (ih I a x).imp fun _ => .imp fun _ h => ⟨h.1.trans l, h.2⟩
    by_cases! y : ℓ (S \ I) < k * δ; · exact (ih _ b y).imp fun _ => .imp fun _ h => ⟨h.1.trans Finset.sdiff_subset, h.2⟩
    refine ⟨I, S \ I, ?_⟩
    rw [Finset.union_sdiff_of_subset l, ← Finset.card_pos, ← Finset.card_pos, a, b]
    exact ⟨le_rfl, by positivity, by positivity, Finset.disjoint_sdiff, by linarith, by linarith⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {J α : Type} {𝒱 : Ultrafilter J} {ι : Type} [Fintype ι] {d e : ℝ}

theorem exists_split (C : K.Sub ι) (l : rk C ≤ Nat.card ι - 1) :
    ∃ (γ : K.Map ι Unit) (σ : K.Map Unit ι), γ.act (ball 0) ≤ ball 0 ∧ σ.act (ball 0) ≤ ball 0 ∧ C ≤ γ.ker ∧ ∀ x, γ (σ x) = x := by
  obtain ⟨p, i, rfl, int⟩ := exists_projector C
  obtain ⟨V, le, rank⟩ := Filling.Limit.exists_le_rank p.ker zero_le_one (by have := Lifting.rk_image_add p ⊤; simp only [top_inf_eq, rk_top] at this; linarith)
  obtain ⟨σ, -, -, -, -, -, all⟩ := exists_basis Unit (lat_le_ball V).within (by simp [rank]) Set.countable_empty (by simp)
  obtain ⟨q, j, rfl, lat⟩ := exists_projector V
  obtain ⟨c, ic, e⟩ := SteinbergRankThree.exists_comp_of_act_le (lat.trans all.symm).le
  have range : σ.range = q.range := by simpa using congr(span $all)
  have inj : σ.ker = ⊥ := rk_eq_zero.1 (by simpa [range, rank] using Lifting.rk_image_add σ ⊤)
  refine ⟨c.comp (1 - p), σ, by grw [act_comp, act_sub_le, int, lat_le_ball]; simpa, all.trans_le (lat_le_ball _),
    image_le_iff.2 fun x _ => by simp [show p (p x) = _ from congr($i x)], fun x => ?_⟩
  have m := range.le (mem_image.2 ⟨x, mem_top, rfl⟩)
  have a : p (σ x) = 0 := by simpa using le m
  obtain ⟨z, -, k⟩ := mem_image.1 m
  have b : σ (c (σ x)) = σ x := k ▸ congr($e _).trans congr($j z)
  simpa [a, sub_eq_zero] using inj.le (show c (σ x) - x ∈ σ.ker by simp [b])

theorem exists_contraction [Nonempty ι] {a : ι → Y.Pt → Bop K} (m : ∀ i, a i ∈ Y.ring) (i) (h : 1 - e < Y.gauss.rank (a i)) :
    ∃ (γ : ι → Bop K) (σ : ι → Y.Pt → K.Map Unit Unit) (s : Y.Pt → K.Map Unit Unit), (∀ i, (γ i).lattice ≤ ball 0 ∧ ∀ y, (σ i y).act (ball 0) ≤ ball 0) ∧
      (∀ y, ∑ i, Bop.val (γ i) * σ i y = 1) ∧ ∀ i, (Y.gauss.mean fun y => rk (σ i y - Bop.val (a i y) * s y).range) ≤ e := by
  classical
  obtain ⟨S, cS, oS⟩ := Y.exists_sites m
  have : Y.gauss.mean.IsMeanExchangeable fun y => (ev (col a) y).range := by
    have := Y.gauss.base_graph_of_matrix_mem_ring (a := col a) fun i _ => m i
    convert this.map .snd with y
    rw [HodgeMetricFramesVote.toMap_eq]; ext x; simp only [mem_image, mem_map]
    exact ⟨fun ⟨z, _, e⟩ => ⟨Sum.elim z x, show (ev (col a) y).graph.Rel z x by simpa, by simp⟩, fun ⟨z, m, e⟩ => ⟨z ∘ .inl, mem_top, by
      simpa [← e] using! (show (ev (col a) y).graph.Rel (z ∘ .inl) (z ∘ .inr) by simpa only [Lin.Sub.Rel, Sum.elim_comp_inl_inr] using! m)⟩⟩
  obtain ⟨M, int, small, gen⟩ := Cover.Rational.exists_le_rk_span_le_and_gens_le (w := Y.gauss.mean) (Z := fun y => (ev (col a) y).range) (R := ⊤) (U := ball 0) (ε := e) (r := Nat.card ι - 1)
    (fun y => (ev (col a) y).range) cS (fun y => Class.HasMap.image (HodgeMetricFramesVote.on_ev.2 fun i _ => oS i y) (Class.top _)) (by simp) (by simpa using! Fintype.card_pos) <| by
      refine (Y.gauss.mean.mono (g := fun y => 1 - (a i y).rank) fun y => ?_).trans_lt (by simp only [Weight.map_sub, mean_const]; exact sub_lt_comm.1 h)
      have : (a i y).rank ≤ rk (ev (col a) y).range := by
        rw [Bop.rank, show Bop.val (a i y) = (Lin.Map.ofMat (.pull fun _ => i)).comp (ev (col a) y) by ext; simp [HodgeMetricFramesVote.ev_apply], Lin.Map.range, image_comp]
        exact Lin.Map.rk_image_le ..
      rw [excess_self₃, add_zero, excess_of_ge₂ le_top, rk_top]
      exact max_le (by linarith) (sub_nonneg.2 (rk_le_one _))
  obtain ⟨γ, σ, iγ, iσ, ker, one⟩ := exists_split _ small
  obtain ⟨u, rfl⟩ := FilledFibreForms.exists_act_ball int.within
  choose t it near using fun y => Generators.exists_solve σ u (ev (col a) y).range
  choose s close using fun y => exists_near (σ - u.comp (t y)) (ev (col a) y) ⊥
  have entry (i) : (γ.comp (.ofMat (.push fun _ : Unit => i))).act (ball 0) ≤ ball 0 := by grw [act_comp, act_ofMat, map_ball_le, iγ]
  choose c hc using fun i => FilledFibreForms.exists_toMap (entry i).within
  replace hc (i) : Bop.val (c i () ()) = γ.comp (.ofMat (.push fun _ : Unit => i)) := by rw [← hc]; ext; simp [Bop.toMap_apply]
  refine ⟨(c · () ()), fun i y => (Lin.Map.ofMat (.pull fun _ => i)).comp (σ - u.comp (t y)), s,
    fun i => ⟨by rw [Bop.lattice, hc]; exact entry i, fun y => by grw [act_comp, act_sub_le, act_comp, it, int, iσ, sup_idem, act_ofMat, map_ball_le]⟩, fun y => Lin.Map.ext fun x => ?_,
    fun i => (Weight.mono _ fun y => ?_).trans gen⟩
  · have z : γ (u (t y x)) = 0 := by simpa using ker (by simp : u (t y x) ∈ span (u.act (ball 0)))
    refine .trans ?_ (show γ (σ x - u (t y x)) = x by simp [one, z])
    simp only [Lin.Map.sum_apply, Lin.Map.mul_apply, hc, Lin.Map.comp_apply, ← map_sum]
    congr 1; ext k; rw [Finset.sum_apply, Fintype.sum_eq_single k fun _ h => by simp [h]]; simp
  refine le_trans ?_ ((near y).trans (gens_mono iσ le_rfl))
  specialize close y
  rw [excess_bot₂, sup_bot_eq] at close
  refine le_trans (le_of_eq ?_) ((Lin.Map.rk_image_le (.ofMat (.pull fun _ : Unit => i)) _).trans close)
  rw [← image_comp]; congr 2; ext; simp [HodgeMetricFramesVote.ev_apply]

noncomputable def const (c : J → Bop K) : Germ Y 𝒱 := val 𝒱 fun j _ => c j

structure Contracts (a : α → Germ Y 𝒱) (I : Finset α) (g : (Germ Y 𝒱)ˣ) : Prop where
  sum : ∃ γ : I → J → Bop K, (∀ i j, (γ i j).lattice ≤ ball 0) ∧ g.1 = ∑ i, const (γ i) * a i
  le : ∀ i ∈ I, tl 0 (a i * g⁻¹.1) ≤ 0

variable {a : α → Germ Y 𝒱} {I : Finset α} {g : (Germ Y 𝒱)ˣ} {x : Germ Y 𝒱}

theorem Contracts.germTail_nonpos_of_contracts (h : Contracts a I g) (k : ∀ i ∈ I, tl d (a i * x) ≤ 0) : tl d (g.1 * x) ≤ 0 := by
  obtain ⟨γ, int, e⟩ := h.sum
  simp only [e, Finset.sum_mul, mul_assoc]
  exact germTail_sum_nonpos fun i _ => (germTail_mul _ _ 0 d).trans (add_nonpos (germTail_nonpos_of_act_ball_le (.of_forall fun j => .of_forall fun _ => by simpa using! int i j)) (k i i.2))

theorem Contracts.mem (h : Contracts a I g) (k : ∀ i ∈ I, a i * x ∈ integers Y 𝒱) : g.1 * x ∈ integers Y 𝒱 := fun d p => h.germTail_nonpos_of_contracts (k · · d p)

theorem exists_contracts [Unbounded (𝒱 : Filter J)] {D} (h : ∀ i, Map.Germs.IsForm D (a i * x)) (ne : I.Nonempty) (unit : ∀ i, IsUnit (a i * x)) : ∃ g, Contracts a I g := by
  obtain ⟨u, -, full, k⟩ := Map.Germs.IsForm.exists_common h I
  choose b poles eq using fun i : I => k i i.2
  have := ne.to_subtype
  have ⟨i⟩ := this
  have big : 1 ≤ rank (val 𝒱 (b i)) := isUnit_iff.1 (eq i ▸ (unit i).mul (full_iff.1 full))
  obtain ⟨c, k⟩ := Map.exists_slow (l := 𝒱) (A := fun _ => (I → {c : Bop K // c.lattice ≤ ball 0} ⊕ Unit) × (I → Y.Pt → K.Map Unit Unit) × (Y.Pt → K.Map Unit Unit))
    (p := fun e j c => (∀ i y, (c.2.1 i y).act (ball 0) ≤ ball 0) ∧ (∀ y, ∑ i, Bop.val ((c.1 i).elim (·.1) 0) * c.2.1 i y = 1) ∧
      ∀ i, (Y.gauss.mean fun y => rk (c.2.1 i y - Bop.val (b i j y) * c.2.2 y).range) ≤ e) fun e p =>
    ((tendsto_rank 𝒱 _).eventually_const_lt ((sub_lt_self 1 p).trans_le big)).mp ((eventually_all.2 (poles · 1 one_pos)).mono fun j m l =>
      let ⟨γ, σ, s, int, one, near⟩ := exists_contraction (a := (b · j)) (fun i => ⟨_, m i⟩) i l
      ⟨(fun i => .inl ⟨γ i, (int i).1⟩, σ, s), fun _ le => ⟨(int · |>.2), one, (near · |>.trans le)⟩⟩)
  let s := x * val 𝒱 u * mk 𝒱 (c · |>.2.2)
  have each (i : I) : a i * s = mk 𝒱 (c · |>.2.1 i) := by
    simp only [s, ← mul_assoc]; rw [eq i]
    exact (mk_eq fun e p => (k e p).mono fun _ h => h.2.2 i).symm
  let γ (i j) : Bop K := ((c j).1 i).elim (·.1) 0
  have one : (∑ i, const (γ i) * a i) * s = 1 := by
    simp only [Finset.sum_mul, mul_assoc, each, const, val_eq, ← map_mul, ← map_sum]
    exact mk_eq (g := 1) fun e p => (k e p).mono fun j h => by simpa [γ, h.2.1, Lin.Map.range, -Finset.univ_eq_attach] using p.le
  obtain ⟨g, e⟩ := isUnit_iff.2 (rank_one.symm.trans_le (one ▸ (rank_mul _ s).1))
  refine ⟨g, ⟨γ, fun i j => by simp only [γ]; cases (c j).1 i; exacts [Subtype.prop ‹_›, by simp], e⟩, fun i m => ?_⟩
  rw [Units.inv_eq_of_mul_eq_one_right (e ▸ one), each ⟨i, m⟩]
  exact germTail_nonpos_of_act_ball_le ((k 1 one_pos).mono fun _ h => .of_forall fun _ => by simpa using h.1 ..)

def Scalar (C : ℝ) (P : Germ Y 𝒱) : Prop := ∀ x, Commute P x ∧ ∀ t, tl t (P * x) = tl (C + t) x

theorem scalar_power (C) : Scalar C (power C : Germ Y 𝒱) := fun x => ⟨power_comm C x, (germTail_power_mul C · x)⟩

theorem Scalar.mul {C D} {P Q : Germ Y 𝒱} (h : Scalar C P) (k : Scalar D Q) : Scalar (D + C) (P * Q) := fun x =>
  ⟨(h x).1.mul_left (k x).1, fun t => by rw [mul_assoc, (h _).2, (k _).2, add_assoc]⟩

theorem exists_core {a k : ℕ → (Germ Y 𝒱)ˣ} (first : ∀ I : Finset ℕ, I.Nonempty → ∃ g, Contracts (a · |>.1) I g)
    (second : ∀ I : Finset ℕ, I.Nonempty → ∃ g, Contracts (fun i => (a i * k i).1) I g) (comm : Pairwise fun i j => Commute (k i) (a j) ∧ Commute (k i) (k j))
    (unit : ∀ i, k i ∈ Submonoid.units (integers Y 𝒱))
    (bound : ∀ e > 0, ∃ C ≥ 0, ∃ P, Scalar C P ∧ ∀ i (I : Finset ℕ), ∃ z : Germ Y 𝒱, rank (P * (a i)⁻¹.1 - z) ≤ e ∧ ∀ j ∈ I, (a j).1 * z ∈ integers Y 𝒱) (p : 0 < e) :
    ∃ (I I' : _) (g g' : (Germ Y 𝒱)ˣ), Contracts (a · |>.1) I g ∧ Contracts (fun i => (a i * k i).1) I' g' ∧ tl e (g * g'⁻¹).1 ≤ e ∧ tl e (g * g'⁻¹)⁻¹.1 ≤ e := by
  choose! g hg using first
  obtain ⟨C, pC, Q, scalar, bound⟩ := bound _ (half_pos p)
  obtain ⟨m, big⟩ := exists_lt_nsmul (mul_pos (half_pos p) (half_pos p)) (C + 1)
  let S := Finset.range (2 ^ m)
  have pos : 0 ≤ C + 1 := by positivity
  obtain ⟨I, I', sub, ne, ne', far, l, l'⟩ := exists_halves (fun I => length (C + 1) (g I * (g S)⁻¹).1) (fun _ => (length_mem pos _).1) m S (by simp [S])
    ((length_mem pos _).2.trans_lt (by simpa using big))
  have int {I T : Finset ℕ} (ne : I.Nonempty) (l : I ⊆ T) : tl 0 (g I * (g T)⁻¹).1 ≤ 0 := (hg I ne).germTail_nonpos_of_contracts fun i m => (hg T (ne.mono l)).le i (l m)
  have near {I I' T : Finset ℕ} (ne : I.Nonempty) (ne' : I'.Nonempty) (a₁ : I ⊆ T) (a₂ : I' ⊆ T) (sub : T ⊆ S)
      (l : length (C + 1) (g T * (g S)⁻¹).1 ≤ length (C + 1) (g I * (g S)⁻¹).1 + e / 2 * (e / 2)) : tl (e / 2) (g I' * (g I)⁻¹).1 ≤ e := by
    have x := germTail_inv_add_length_le (int ne a₁) (int (ne.mono a₁) sub) (half_pos p).le pos
    have y : tl (C + 1) (g S * (g I)⁻¹).1 ≤ e / 2 := by
      have ⟨i, m⟩ := ne
      obtain ⟨z, small, mem⟩ := bound i S
      rw [← (scalar _).2, show Q * (g S * (g I)⁻¹).1 = (g S).1 * (Q * (a i)⁻¹.1 - z) * ((a i).1 * (g I)⁻¹.1) + (g S).1 * z * ((a i).1 * (g I)⁻¹.1) by
        rw [← add_mul, ← mul_add]; simp [mul_assoc, (scalar _).1.left_comm]]
      grw [germTail_add_le, germTail_le_rank, (rank_mul ..).1, (rank_mul ..).2.1, small, germTail_mul _ _ 1 0, (hg I ne).le i m, (hg S (by simp [S])).mem mem 1 one_pos]; simp
    rw [show g I' * (g I)⁻¹ = g I' * (g T)⁻¹ * (g I * (g T)⁻¹)⁻¹ by group, Units.val_mul]
    rw [show g I * (g T)⁻¹ * (g T * (g S)⁻¹) = g I * (g S)⁻¹ by group, show (g I * (g S)⁻¹)⁻¹ = g S * (g I)⁻¹ by group] at x
    grw [germTail_mul _ _ 0 (e / 2), int ne' a₂]; nlinarith
  obtain ⟨g', hg'⟩ := second I' ne'
  obtain ⟨P, mP, out, inn⟩ : ∃ P ∈ (integers Y 𝒱).units, (∀ j ∉ I', Commute P (a j) ∧ Commute P (k j)) ∧ ∀ i ∈ I', Commute (P * (k i)⁻¹) (a i) := by
    clear * - comm unit
    induction I' using Finset.induction with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert i T m ih =>
      obtain ⟨P, mP, out, inn⟩ := ih
      refine ⟨k i * P, mul_mem (unit i) mP, fun j h => ?_, (Finset.forall_mem_insert ..).2 ⟨by simpa [← (out i m).2.eq] using (out i m).1, fun j h => ?_⟩⟩
      · exact ⟨(comm (by grind)).1.mul_left (out j (by grind)).1, (comm (by grind)).2.mul_left (out j (by grind)).2⟩
      exact mul_assoc (k i) .. ▸ (comm (by grind)).1.mul_left (inn j h)
  have step {L b g : (Germ Y 𝒱)ˣ} (m : L ∈ (integers Y 𝒱).units) (c : Commute L b) (h : tl 0 (b * g).1 ≤ 0) : b.1 * (L * g).1 ∈ integers Y 𝒱 := by
    rw [← Units.val_mul, ← c.left_comm]; exact mul_mem m.1 (mem_integers h)
  have three {x y z u : (Germ Y 𝒱)ˣ} (a : x.1 ∈ integers Y 𝒱) (b : tl (e / 2) y.1 ≤ e) (c : z.1 ∈ integers Y 𝒱) (k : u = x * y * z) : tl e u.1 ≤ e := by
    grw [k, Units.val_mul, germTail_mul _ _ (3 * e / 4) (e / 4), Units.val_mul, germTail_mul _ _ (e / 4) (e / 2), a _ (by positivity), c _ (by positivity), b]; simp
  have same {L} (m : L ∈ (integers Y 𝒱).units) (c : ∀ j ∉ I', Commute L (a j)) : (g I * (L * (g I)⁻¹)).1 ∈ integers Y 𝒱 :=
    (hg I ne).mem fun i h => step m (c i (Finset.disjoint_left.1 far h)) ((hg I ne).le i h)
  have mL (i) := mul_mem mP (inv_mem (unit i))
  refine ⟨I, I', g I, g', hg I ne, hg', three (z := g I' * (P * g'⁻¹)) (same (inv_mem mP) (out · · |>.1.inv_left)) (near ne' ne (by simp) (by simp) sub l')
    ((hg I' ne').mem fun i h => ?_) (by group), three (x := g' * (P⁻¹ * (g I')⁻¹)) (hg'.mem fun i h => ?_) (near ne ne' (by simp) (by simp) sub l) (same mP (out · · |>.1)) (by group)⟩
  · simpa [mul_assoc] using step (g := k i * g'⁻¹) (mL i) (inn i h) (by simpa [mul_assoc] using hg'.le i h)
  simpa [mul_assoc] using step (g := (g I')⁻¹) (inv_mem (mL i)) (inn i h).inv_left ((hg I' ne').le i h)

end SteinbergForms.Canonical.Folding.Cores
