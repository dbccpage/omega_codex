import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Ring

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {θ ε : ℝ} {S : Set Site} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {V : ValuedPow 𝒰 1 K} {v : SteinbergRankThree.Limit.Scaled V} {a b : ℕ → Y.Pt → Bop K} {L : (constant Y v).Limit} {f g : L.Pt → Bop V.K} {D : Filling.Divisor n} {N : Nearly Y}
  {J : Type} [Fintype J]
set_option linter.unusedSectionVars false

@[scoped simp] theorem height_limit : L.gauss.height D = 0 := by simp [L.height_eq]
theorem sites_constant : L.sites = Y.sites := L.sites_eq.trans (Set.iUnion_const Y.sites)

theorem Rep.eventually (h : Rep L a f) (e : ∀ᶠ i in 𝒰, a i = b i) : Rep L b f := h.mono fun _ h => let ⟨t, l⟩ := h.le
  Canonical.Limit.tends_of_rank h (Canonical.Limit.tame (t := t) ((e.and l).mono fun _ h => by dsimp only; rw [← h.1]; exact h.2)) (tendsto_const_nhds.congr' (e.mono fun _ e => by simp [e]))

theorem exists_all {α : Type*} {P : α → Prop} {a : ℕ → α} {z} (p : P z) (h : ∀ᶠ i in 𝒰, P (a i)) : ∃ b : ℕ → α, (∀ i, P (b i)) ∧ ∀ᶠ i in 𝒰, b i = a i := by
  classical exact ⟨fun i => if P (a i) then a i else z, fun _ => by dsimp only; split <;> assumption, h.mono (by simp +contextual)⟩

theorem exists_rep' {t} (h : ∀ᶠ i in 𝒰, ∀ y, Deep t (a i y)) : ∃ f, Rep L a f :=
  let ⟨_, d, e⟩ := exists_all (P := fun a : Y.Pt → Bop K => ∀ y, Deep t (a y)) (z := 0) (fun _ => .zero) h; (exists_rep d).imp fun _ h => h.eventually e

variable (𝒰) in
def Narrow (S : Set Site) (D : Filling.Divisor n) (a : ℕ → Y.Pt → Bop K) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒰, Y.Integral (D + std n fun _ => ε) (a i) ∧ Off S (a i)

theorem narrow_of {e : ℕ → Fin 2 → ℝ} (z : Y.gauss.height D = 0) (t : Tendsto e 𝒰 (𝓝 0)) (h : ∀ᶠ i in 𝒰, Y.Integral (D + std n (e i)) (a i) ∧ Off S (a i)) : Narrow 𝒰 S D a :=
  fun _ p => (h.and (eventually_all.2 fun k => (t.apply_nhds k).eventually_le_const p)).mono fun _ h => ⟨widen h.1.1 (add_le_add le_rfl (std_le h.2)), h.1.2⟩

variable (L) in
theorem Narrow.exists_form (h : Narrow 𝒰 S D a) (z : Y.gauss.height D = 0 := by simp) : ∃ f, L.Integral D f ∧ Off S f ∧ Rep L a f := by
  classical
  obtain ⟨e, t, m, k⟩ := exists_slow (of_pos h)
  obtain ⟨b, h, eq⟩ : ∃ b : ℕ → _, (∀ i, Y.Integral (D + std n fun _ => e i) (b i) ∧ Off S (b i)) ∧ ∀ᶠ i in 𝒰, b i = a i :=
    ⟨fun i => if Y.Integral (D + std n fun _ => e i) (a i) ∧ Off S (a i) then a i else 0, fun _ => by dsimp only; split; exacts [‹_›, ⟨.zero, .zero⟩], k.mono (by simp +contextual)⟩
  obtain ⟨f, mem, o, r⟩ := L.exists_form (D := D) (t := 0) (a := b) ⟨⟨_, fun i => ⟨le_add_of_nonneg_right (Divisor.std_nonneg fun _ => (m i).1.le), (h i).1.mem⟩,
    by simpa [← Pi.zero_def] using (tendsto_pi_nhds.2 fun _ : Fin 2 => t).const_add (Divisor.deg D)⟩, fun i => by rw [zero_mul]; exact (h i).1.above (by simpa)⟩ (h · |>.2)
  have r : Rep L b f := L.gauss.ae_le r
  exact ⟨f, (integral_iff height_limit).2 ⟨mem, r.above (.of_forall fun i => (h i).1.above (by simpa))⟩, o, r.eventually eq⟩

variable (L) in
theorem exists_ratio (c : S.Countable) (h : Narrow 𝒰 S 0 a) (k : Narrow 𝒰 S D b) (z : Y.gauss.height D = 0) (p : 0 < θ)
    (full : ∀ ε > 0, ∀ᶠ i in 𝒰, θ - ε ≤ Y.gauss.length 0 θ (a i)) : ∃ g u w, (L.Integral D g ∧ Off S g) ∧ L.Inverse 0 u w ∧ (Off S u ∧ Off S w) ∧ Rep L a u ∧ Rep L b (g * u) := by
  obtain ⟨⟨u, i, o, r⟩, f, j, off, s⟩ := And.intro (h.exists_form L) (k.exists_form L z)
  obtain ⟨w, e, ow⟩ := Fibre.exists_inverse L.gauss (by simp) c (Fibre.integral_iff.2 i) o p
    (by simpa [Frames.List.depth] using le_of_forall_sub_le fun ε p => ge_of_tendsto (r.tendsto_length 0 θ) (full ε p))
  exact ⟨f * w, u, w, ⟨j.mul e.right, off.mul ow⟩, e, ⟨o, ow⟩, r, s.congr (L.gauss.ae_le (e.symm.mul.mono fun x (h : w x * u x = 1) => by simp [mul_assoc, h]))⟩

theorem exists_fraction {D : J → _} {f : J → _} (c : S.Countable) (z : ∀ j, Y.gauss.height (D j) = 0) (h : ∀ j, L.Integral (D j) (f j) ∧ Off S (f j)) :
    ∃ u w p, L.Inverse 0 u w ∧ (Off S u ∧ Off S w) ∧ Rep L p u ∧ Narrow 𝒰 S 0 p ∧ ∀ j, ∃ q, Rep L q (f j * u) ∧ Narrow 𝒰 S (D j) q := by
  obtain ⟨u, p, unit, -, ⟨⟨P, mp, tp⟩, dp⟩, op, gp, H⟩ := L.fraction c h
  choose q rq oq gq using H
  choose E mq tq using fun j => (rq j).poles
  let X i := P i + ∑ j, (E j i - D j)
  have small : Tendsto (fun i => Divisor.deg (X i)) 𝒰 (𝓝 0) := by simpa [X] using tp.add (tendsto_finsetSum .univ fun j _ => (tq j).sub_const (Divisor.deg (D j)))
  have pos i j (_ : j ∈ Finset.univ) := sub_nonneg.2 (mq j i).1
  have (i : ℕ) : ∃ w ∈ Y.forms (std n (Divisor.deg (X i)) - X i), Off S w ∧ ∀ᶠ y in Y.gauss.mean.ae, (w y).lattice = ball 0 := by
    have d : Divisor.deg (std n (Divisor.deg (X i)) - X i) = 0 := by rw [map_sub, Divisor.deg_std, sub_self]
    generalize std n (Divisor.deg (X i)) - X i = E at d
    obtain ⟨a, b, e, o, -⟩ := Y.exists_unit d c
    refine ⟨pw (Y.gauss.height E) * a, Y.mul_mem' (Y.const_mem _) e.left.mem, Off.pw.mul o, ?_⟩
    filter_upwards [Y.gauss.ae_le e.lattice, Y.gauss.ae_weight E] with y a b
    simp [a, ← b, Y.gauss.weight_of_deg d]
  choose w mw ow lw using this
  have key {D} {E : ℕ → _} {q : ℕ → _} (z : Y.gauss.height D = 0) (m : ∀ i, q i ∈ Y.forms (E i)) (l : ∀ i, E i - D ≤ X i) (d : ∀ i, Above Y (0 * 1) (q i)) (o : ∀ i, Off S (q i)) :
      Narrow 𝒰 S D (q * w) := narrow_of z small (.of_forall fun i => ⟨(integral_iff (by rw [map_add, height_std, z, add_zero])).2
    ⟨Y.mul_mem' (Y.forms_mono (sub_le_iff_le_add.1 (l i)) (m i)) (mw i), (d i).mul (t := 0) ((lw i).mono fun _ h => deep_iff.2 h.le)⟩, (o i).mul (ow i)⟩)
  have le i : P i - 0 ≤ X i := (sub_zero _).trans_le (le_add_of_nonneg_right (Finset.sum_nonneg (pos i)))
  have np := key (map_zero _) (mp · |>.2) le dp op
  obtain ⟨W, -, -, rw'⟩ := (key (q := 1) (map_zero _) (fun i => Y.one_mem (mp i).1) le (fun _ => Above.one.mono) fun _ => .one).exists_form L
  have rp : Rep L p u := L.gauss.ae_le gp
  have full : L.gauss.length 0 1 u = 1 :=
    (L.gauss.mean.congr_ae (g := fun _ => 1) (L.gauss.ae_le (unit.unit.mono fun _ h => by simp [lenIn, h, len_ball_ball]))).trans (by simp)
  obtain ⟨-, U, I, -, e, o, r, -⟩ := exists_ratio L c np np (map_zero _) one_pos fun ε z =>
    ((rp.tendsto_length 0 1).eventually_const_le (by linarith)).mono fun i (l : 1 - ε ≤ _) =>
      l.trans_eq (Y.gauss.mean.congr_ae ((lw i).mono fun _ h => by simp only [lenIn, Pi.mul_apply, Bop.lattice_mul, h]; rfl))
  rw [one_mul] at rw'
  exact ⟨U, I, _, e, o, r, np, fun j => ⟨_, (Rep.mul (L.gauss.ae_le (gq j)) rw').congr ((r.and (rp.mul rw')).mono fun _ h => by simp [h.1.unique h.2, mul_assoc]),
    key (z j) (mq j · |>.2) (fun i => le_add_of_nonneg_of_le (mp i).1 (Finset.single_le_sum (pos i) (Finset.mem_univ j))) (rq j).deep (oq j)⟩⟩

theorem _root_.SteinbergForms.Filling.Forms.Inverse.ae {u w} (e : Y.Inverse 0 u w) : ∀ᶠ y in Y.gauss.mean.ae, (u y).lattice = ball 0 ∧ u y * w y = 1 ∧ w y * u y = 1 :=
  Y.gauss.ae_le (Eventually.and (by simpa using e.lattice) (e.mul.and e.symm.mul))

theorem _root_.SteinbergForms.Filling.Forms.Inverse.full {u w} (e : Y.Inverse 0 u w) {s} (l : s ≤ 0) (p : 0 ≤ θ) : Y.gauss.length s θ u = θ :=
  (Y.gauss.mean.congr_ae (g := fun _ => θ) (e.ae.mono fun _ h => by simp [lenIn, h.1, l, len_ball_ball p])).trans (by simp)

def Formal (ε : ℝ) (D : Filling.Divisor n) (a : Y.Pt → Bop K) : Prop := ∃ c s, Y.Integral (0 + std n fun _ => ε) c ∧ Y.Integral (D + std n fun _ => ε) s ∧
  1 - ε ≤ Y.gauss.length 0 1 c ∧ meanValuationCount Y ε⁻¹ (s - a * c) < ε

theorem exists_formal (h : L.Integral D f) (z : Y.gauss.height D = 0) : ∃ a, Rep L a f ∧ (∀ i y, Deep (-1) (a i y)) ∧ ∀ ε > 0, ∀ᶠ i in 𝒰, Formal ε D (a i) := by
  obtain ⟨u, w, p, e, -, r, np, H⟩ := exists_fraction Set.countable_empty (fun _ : Unit => z) fun _ => ⟨h, off_empty _⟩
  obtain ⟨⟨q, s, nq⟩, b, t, -⟩ := And.intro (H ()) (r.exists_inverse (e.left.above (Y := L.toFibre)) (e.right.above (Y := L.toFibre)) (e.ae.mono fun _ => And.right))
  have k : Rep L (q * b) f := (s.mul t).congr (e.ae.mono fun _ h => by simp [mul_assoc, h])
  obtain ⟨a, _, -, m, d, l⟩ := exists_trim (k.above_iff.1 h.above)
  replace d i y : Deep (-1) (a i y) := (d i y).mono (by linarith [(m i).2])
  refine ⟨a, k.of_rank d l, d, fun ε pos => ?_⟩
  filter_upwards [np ε pos, nq ε pos, (r.tendsto_length 0 1).eventually_const_le ((sub_lt_self 1 pos).trans_eq (e.full le_rfl zero_le_one).symm),
    (s.eq_iff ((k.of_rank d l).mul r)).1 .rfl ε⁻¹ ε pos] with i a b c d using ⟨_, _, a.1, b.1, c, d⟩

theorem Rep.exists_form (h : Rep L a f) (z : Y.gauss.height D = 0) {e : ℕ → ℝ} (t : Tendsto e 𝒰 (𝓝[>] 0)) (k : ∀ᶠ i in 𝒰, Formal (e i) (D + std n fun _ => e i) (a i)) :
    ∃ g, L.Integral D g ∧ Rep L a g := by
  obtain ⟨c, k⟩ := k.choice
  obtain ⟨s, k⟩ := k.choice
  have o := t.mono_right nhdsWithin_le_nhds
  have p : Tendsto (fun i (_ : Fin 2) => e i) 𝒰 (𝓝 0) := tendsto_pi_nhds.2 fun _ => o
  obtain ⟨g, u, w, i, inv, -, rc, rs⟩ := exists_ratio L Set.countable_empty (narrow_of (map_zero _) p (k.mono fun _ h => ⟨h.1, off_empty _⟩))
    (narrow_of (a := s) z (by simpa only [add_zero] using p.add p) (k.mono fun _ h => ⟨by simpa only [map_add, add_assoc] using h.2.1, off_empty _⟩)) z one_pos
    fun ε p => (k.and (o.eventually_le_const p)).mono fun _ h => by linarith [h.1.2.2.1, h.2]
  refine ⟨g, i.1, h.congr ?_⟩
  filter_upwards [inv.ae, (rs.eq_iff (h.mul rc)).2 fun θ ε p => (k.and ((o.eventually_le_const p).and (t.inv_tendsto_nhdsGT_zero.eventually_ge_atTop θ))).mono
    fun _ h => (tally_mono _ h.2.2).trans_lt (h.1.2.2.2.trans_le h.2.1)] with x h k
  simpa [mul_assoc, h] using congr($k.symm * w x)

theorem exists_limit {I J : Type} [Countable I] [Countable J] {D : J → Filling.Divisor n} {F : I → J → L.Pt → Bop V.K} {T : I → Finset J} {θ : I → ℝ} {o τ l}
    (z : ∀ j, Y.gauss.height (D j) = 0) (mem : ∀ i j, F i j ∈ ring L N) (h : ∀ s : Finset I, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ x : J → L.Pt → Bop V.K,
      (∀ j, L.Integral (D j + std n fun _ => ε) (x j) ∧ IsRationalToDepth (Y := L.toFibre) (ring L N) ε⁻¹ (x j)) ∧ (∀ i ∈ s, meanValuationCount L.toFibre (θ i - ε) (∑ j ∈ T i, F i j * x j) ≤ ε) ∧
        l - ε ≤ L.gauss.length 0 τ (x o)) :
    ∃ x : J → L.Pt → Bop V.K, (∀ j, L.Integral (D j) (x j) ∧ x j ∈ ring L N) ∧ (∀ i, Above L.toFibre (θ i) (∑ j ∈ T i, F i j * x j)) ∧ l ≤ L.gauss.length 0 τ (x o) := by
  classical
  choose _ G _ rep _ using mem
  obtain ⟨β, t, k⟩ := slowly (𝒰 := 𝒰) (l := atTop ×ˢ 𝓝[>] 0) (P := fun (β : (Finset I × Finset J) × ℝ) i => ∃ a : J → Y.Pt → Bop K, (∀ j y, Deep (-1) (a j y)) ∧
      (∀ j ∈ β.1.2, Formal β.2 (D j + std n fun _ => β.2) (a j) ∧ ∃ b, N.Near β.2 b ∧ meanValuationCount Y (β.2⁻¹ - 1) (a j - b) < β.2) ∧
      (∀ r ∈ β.1.1, meanValuationCount Y (θ r - 2 * β.2) (∑ j ∈ T r, G r j i * a j) < 2 * β.2) ∧ l - 2 * β.2 ≤ Y.gauss.length 0 τ (a o)) <| by
    refine (frequently_curry_iff _).2 (.of_forall fun s => Eventually.frequently ?_) |>.filter_mono curry_le_prod
    filter_upwards [h s.1, self_mem_nhdsWithin] with ε ⟨x, form, eq, long⟩ (pos : 0 < ε)
    choose a r d f using fun j => exists_formal (form j).1 (by simp [z])
    refine (((eventually_all_finset s.2).2 fun j _ => (f j ε pos).and ?_).and (((eventually_all_finset s.1).2 fun i m =>
      (Rep.sum _ fun j => (rep i j).mul (r j)).meanValuationCount_lt (by linarith) ((eq i m).trans_lt (by linarith))).and
        (((r o).tendsto_length 0 τ).eventually_const_le (by linarith)))).mono fun i h => ⟨(a · i), (d · i), h⟩
    obtain ⟨g, ⟨_, b, -, s, near⟩, e⟩ := (form j).2
    exact ((near ε pos).and (((r j).sub s).above_iff.1 e _ (sub_one_lt _) ε pos)).mono fun _ h => ⟨_, h⟩
  obtain ⟨a, k⟩ := k.choice
  have zero := t.snd.mono_right nhdsWithin_le_nhds
  have each j := (k.and (t.fst.eventually_ge_atTop (∅, {j}))).mono fun _ h => h.1.2.1 j (h.2.2 (Finset.mem_singleton_self j))
  choose f r using fun j => exists_rep' (L := L) (k.mono fun _ h => h.1 j)
  choose x int r using fun j => (r j).exists_form (z j) t.snd ((each j).mono fun _ => And.left)
  refine ⟨x, fun j => ⟨int j, ?_⟩, fun i => (Rep.sum _ fun j => (rep i j).mul (r j)).above_iff.2 fun s l ε pos => ?_,
    by simpa using le_of_tendsto_of_tendsto ((zero.const_mul 2).const_sub l) ((r o).tendsto_length 0 τ) (k.mono fun _ h => h.2.2.2)⟩
  · obtain ⟨b, k⟩ := ((each j).mono fun _ h => h.2).choice
    refine (r j).mem (b := b) (int j).above (fun ε pos => (k.and (zero.eventually_le_const pos)).mono fun _ h => N.mono h.1.1 h.2) fun s ε pos => ?_
    filter_upwards [k, zero.eventually_le_const pos, t.snd.inv_tendsto_nhdsGT_zero.eventually_ge_atTop (s + 1)] with i h a b
    exact ((meanValuationCount_sub_comm ..).trans_le (tally_mono _ (le_sub_iff_add_le.2 b))).trans_lt (h.2.trans_le a)
  filter_upwards [k, t.fst.eventually_ge_atTop ({i}, ∅), zero.eventually_le_const (half_pos pos), zero.eventually_le_const (half_pos (sub_pos.2 l))] with _ h m _ _
  exact (tally_mono _ (by linarith)).trans_lt ((h.2.2.1 i (m.1 (Finset.mem_singleton_self i))).trans_le (by linarith))

theorem values_le {P : Type} {f : J → P → Bop K} {y} (h : ∀ j, Deep 0 (f j y)) : values f y ≤ ball 0 := Finset.sup_le fun j _ => deep_iff.1 (h j)

theorem exists_general {f : J → L.Pt → Bop V.K} (p : 0 < θ) (h : ∀ j, f j ∈ ring L N ∧ Above L.toFibre 0 (f j)) : ∃ a : J → L.Pt → Bop V.K,
    (∀ j, a j ∈ ring L N ∧ L.Integral 0 (a j)) ∧ (L.gauss.mean fun y => dep θ (values f y) ⊥) ≤ L.gauss.length 0 θ (∑ j, f j * a j) := by
  choose _ _ _ good using fun j => exists_good (h j).2 (h j).1
  choose z m w e b _ r near d using fun j => (good j).exists_integral
  obtain ⟨η, t, pos, near⟩ := exists_slow (of_pos fun ε p => eventually_all.2 (near · ε p))
  obtain ⟨a, k⟩ := (near.mono fun i h => N.general p (pos i).1 fun j => ⟨h j, (d j i · |>.1)⟩).choice
  have int j : ∀ᶠ i in 𝒰, Deep (0 * 1) (a i j) := k.mono fun _ h => (h.1 j).1.mono
  choose c goes using fun j => exists_goes v (int j)
  have s j : Rep L (fun i _ => a i j) fun _ => c j := .of_forall fun _ => goes j
  refine ⟨fun j => z j * fun _ => c j, fun j => ⟨mul_mem (m j) ⟨0, _, .of_forall fun _ => (goes j).deep v (int j), s j, fun _ p => k.mono fun _ h => N.mono (h.1 j).2 p.le⟩,
    (e j).left.mul (.const (Bop.deep_zero_iff.1 ((goes j).deep v (int j))))⟩, ?_⟩
  have lim := tendsto_mean L (f := fun i y => dep θ (values (b · i) y) ⊥) (F := fun y => dep θ (values f y) ⊥) (fun _ _ => ⟨PairedFactors.dep_nonneg .., PairedFactors.dep_le_card p.le ..⟩) <| by
    filter_upwards [eventually_all.2 r, eventually_all.2 (e · |>.ae), eventually_all.2 (h · |>.2)] with x r e i
    simp only [PairedFactors.dep_eq (values_le i), fun i y => PairedFactors.dep_eq (θ := θ) (values_le (f := (b · i)) (d · i y |>.1)), sup_bot_eq]
    have := (Canonical.Limit.Fills.finsetSup .univ fun j => Canonical.Limit.fills (r j)).tendsto v θ
    simpa [values, Bop.lattice, show ∀ j, (Bop.val (z j x)).act (ball 0) = _ from (e · |>.1)] using this
  simpa [mul_assoc] using le_of_tendsto_of_tendsto lim ((t.const_mul (2 * θ * (Fintype.card J + 1))).add ((Rep.sum .univ fun j => (r j).mul (s j)).tendsto_length 0 θ)) <|
    k.mono fun i h => (Y.gauss.mean.mono fun y => PairedFactors.dep_triangle p.le _ (∑ j, b j i y * a i j).lattice _).trans <| by
      rw [Weight.map_add]; exact add_le_add h.2 (by simp [Frames.List.length, dep, lenIn])

theorem tendsto_image {s : J → ℕ → _} {f : J → _} {w} (h : ∀ j, Rep L (s j) (f j)) (k : ∀ j, ∀ᶠ i in 𝒰, Form Y w (s j i)) (m : ∀ j, Form L.toFibre w (f j)) (u θ) :
    Tendsto (fun i => len (image Y u (u + w) (s · i)) (ball θ)) 𝒰 (𝓝 (len (image L.toFibre u (u + w) f) (ball θ))) := by
  choose b form e using fun j => exists_all (P := Form Y w) (z := 0) ⟨.zero, .zero⟩ (k j)
  refine ((Canonical.Limit.Fills.finsetSup .univ fun j => Canonical.Limit.fills (L.tends_act (D := std n u) (E := std n (u + w)) (t := 0) (a := b j) (by simp)
    (fun i => ⟨by simpa using (Fibre.integral_iff.2 (form j i).1).vanishes, sites_constant (L := L) ▸ (form j i).2⟩) ⟨by simpa using (m j).1.mem, (m j).2⟩
    ((h j).eventually ((e j).mono fun _ => .symm)))).tendsto v θ).congr' ((eventually_all.2 e).mono fun i e => ?_)
  have {d} (h : Y.dim = d) : len (Finset.univ.sup fun j => (h ▸ Y.act (std n u) (std n (u + w)) (s j i) : K.Map (Fin (d (std n u))) (Fin (d (std n (u + w))))).act (ball 0)) (ball θ) =
    len (image Y u (u + w) (s · i)) (ball θ) := by subst h; rfl
  simpa only [e, mul_one, div_one] using this (L.dim_eq i)

end SteinbergForms.Canonical.Model.Const
