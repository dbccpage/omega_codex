import Gln.GaussianModel.AllRanks.ModeratePlaces.StableMultiplicities
import Gln.GaussianModel.AllRanks.ModeratePlaces.SpecialisationLimit
import Gln.GaussianModel.AllRanks.Volume.SystemEnlargement
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeVolume

noncomputable section
namespace FormsAsCovers.Graph.JointVariety
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Volume Grand.Toric Grand.Place
open Grand.Variety (Consts Serves ideal emb)
open Submodule (subset_span)
open scoped Pointwise Grand.Volume

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {W M N : I → Finset F}
  {g h : I → F} {Λ : ℝ} {m : ℕ} {P Q : Val E → ℝ}

variable (𝓒) in
def defect (g : I → F) (W : I → Finset F) (Λ : ℝ) : ℝ := 𝓒.tail (single g * W ⊔ W) Λ - 𝓒.tail W Λ

theorem span_single_mul_sup_le_iff {n} {X : Submodule Kᵐᵒᵖ F} : sp K ((single g * W ⊔ W) n) ≤ X ↔ ∀ w ∈ W n, g n * w ∈ X ∧ w ∈ X := by
  simp [finsetSpan_le, or_imp, forall_and, Finset.mem_mul]

theorem mem_step (K) [OpField K] [Consts K F] (g : I → F) {n w} (m : w ∈ W n) :
    g n * w ∈ sp K ((single g * W ⊔ W) n) ∧ w ∈ sp K ((single g * W ⊔ W) n) := span_single_mul_sup_le_iff.1 le_rfl w m

section
variable (p : 0 < Λ)
include p

theorem defect_nonneg : 0 ≤ defect 𝓒 g W Λ := sub_nonneg.2 (𝓒.tail_le_of_le p le_sup_right)

theorem defect_add : defect 𝓒 (g + h) W Λ ≤ defect 𝓒 g W Λ + defect 𝓒 h W Λ := by
  have a := 𝓒.tail_submodular p (M := single g * W ⊔ W) (N := single h * W ⊔ W) (V := W) le_rfl (by simp)
  have b := 𝓒.tail_mono p (M := single (g + h) * W ⊔ W) (N := (single g * W ⊔ W) ⊔ (single h * W ⊔ W)) <| .of_forall fun n => span_single_mul_sup_le_iff.2 fun w m => by
    rw [Pi.add_apply, add_mul]
    exact ⟨add_mem (finsetSpan_mono Finset.subset_union_left (mem_step K g m).1) (finsetSpan_mono Finset.subset_union_right (mem_step K h m).1), subset_span (by simp [m])⟩
  unfold defect; linarith

theorem tail_single_add_le (q : I → F) : 𝓒.tail (single q * (M ⊔ N)) Λ + 𝓒.tail N Λ ≤ 𝓒.tail (M ⊔ N) Λ + 𝓒.tail (single q * N) Λ := by
  obtain ⟨P, κ, a, b, c, d⟩ := 𝓒.exists_reads [single q * (M ⊔ N), N, M ⊔ N, single q * N]
  exact le_of_tendsto_of_tendsto' ((a.tendsto p).add (b.tendsto p)) ((c.tendsto p).add (d.tendsto p)) fun n => by
    simpa [Finset.singleton_mul, smul_mul_assoc] using
      tail_smul_add_le (K := K) (mul_pos p (a.pos n)) (Finset.mul_subset_mul_right (t := P n) (M n).subset_union_right) (q n)

theorem defect_mul : defect 𝓒 (g * h) W Λ ≤ defect 𝓒 g W Λ + defect 𝓒 h W Λ := by
  have a := 𝓒.tail_submodular p (U := single (g * h) * W ⊔ W) (M := single g * (single h * W ⊔ W)) (N := single g * W ⊔ W) (V := single g * W)
    (by rw [mul_sup', map_mul, mul_assoc]; exact sup_le_sup le_sup_left le_sup_right) (by simp [mul_sup'])
  have b := tail_single_add_le (𝓒 := 𝓒) (M := single h * W) (N := W) p g
  unfold defect; linarith

theorem defect_const {c : I → K} (a : Apt (single (coeff F c)) W) : defect 𝓒 (coeff F c) W Λ ≤ 0 :=
  sub_nonpos.2 <| 𝓒.tail_mono p <| .of_forall fun n => span_single_mul_sup_le_iff.2 fun w m =>
    ⟨(a.1 n _ (Finset.mem_singleton_self _) w m).commute.eq ▸ Submodule.smul_mem _ (MulOpposite.op (c n)) (subset_span m), subset_span m⟩

variable [Countable I]

theorem defect_near (h) : defect 𝓒 g W Λ ≤ ‖UltraPower.mk 𝒰 (g - h)‖ + defect 𝓒 h W Λ := by
  rw [defect, defect, ← add_sub_assoc, sub_le_sub_iff_right]
  exact 𝓒.tail_le_add p (UltraPower.tendsto_rank 𝒰 (g - h)) <| .of_forall fun n => span_single_mul_sup_le_iff.2 fun w m =>
    ⟨Submodule.mem_sup.2 ⟨_, (mem_step K h m).1, _, ⟨w, rfl⟩, by simp [sub_mul]⟩, Submodule.mem_sup_left (mem_step K h m).2⟩

theorem defect_inverse (e : UltraPower.mk 𝒰 (h * g) = 1) : defect 𝓒 h W Λ ≤ defect 𝓒 g W Λ := by
  rw [defect, defect, sub_le_sub_iff_right]
  refine (𝓒.tail_le_add (N := single h * (single g * W ⊔ W)) p (UltraPower.tendsto_rank 𝒰 (1 - h * g)) <| .of_forall fun n => span_single_mul_sup_le_iff.2 fun w m =>
    ⟨Submodule.mem_sup_left (subset_span (Finset.mul_mem_mul (by simp) (by simp [m]))), Submodule.mem_sup.2 ⟨h n * (g n * w),
      subset_span (Finset.mul_mem_mul (by simp) (Finset.mem_union_left _ (Finset.mul_mem_mul (by simp) m))), _, ⟨w, rfl⟩, by simp [sub_mul, mul_assoc]⟩⟩).trans ?_
  rw [map_sub, e]; simpa using 𝓒.tail_single_mul p h _

end

def Counts (𝓜 : Monos E 𝓒) (Y : Numbers E m) : Prop := ∀ P, IsPolytope P → ∃ W, 𝓜.Fills W (points P) ∧ 𝓒.HasMult W (vol Y P)

def IsSection (𝓜 : Monos E 𝓒) (Q : Val E → ℝ) (g : I → F) : Prop := ∃ a : ℕ, 𝓜.Below (single g) (points (a • Q))

variable {𝓜 : Monos E 𝓒} {Y : Numbers E m}

namespace Counts
variable (c : Counts 𝓜 Y)
include c

theorem hasMult (p : IsPolytope P) (f : 𝓜.Fills W (points P)) : 𝓒.HasMult W (vol Y P) := fun Λ l => by
  obtain ⟨V, v, e⟩ := c P p
  rw [((f.sub v le_rfl).le.tail_le l).antisymm ((v.sub f le_rfl).le.tail_le l), e Λ l]

theorem exists_fills_apt (p : IsPolytope P) (z : 0 ≤ P) (R) : ∃ W, 𝓜.Fills W (points P) ∧ 1 ≤ W ∧ Apt R W := by
  obtain ⟨V, v, -⟩ := c P p
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul V R
  refine ⟨g • V ⊔ 1, ?_, le_sup_right, (a.sup .one).symm⟩
  convert (v.copy g).sup .one
  exact (Set.union_eq_left.2 (by simpa [mem_points] using z)).symm

variable [Module ℚ E] (q : IsPolytope Q) (z : 0 ≤ Q) (pos : 0 < vol Y Q)
include q z pos

theorem defect_le {a t : ℕ} (s : 𝓜.Below (single g) (points (a • Q))) (t0 : 0 < t) (f : 𝓜.Fills W (points (t • Q))) (d : Apt (single g) W) :
    defect 𝓒 g W (vol Y (t • Q) + vol Y (t • Q)) ≤ (((a : ℝ) / t + 1) ^ m - 1) / 2 := by
  obtain ⟨V, v, e⟩ := c _ (q.nsmul (a + t))
  have p : 0 < vol Y (t • Q) := by rw [Lower.vol_nsmul _ q]; positivity
  have l := (((s.mul f.below d).mono (B := points ((a + t) • Q)) (by rw [add_smul, points_add (q.nsmul a) (q.nsmul t)])).sup
    (f.below.mono (points_mono (nsmul_le_nsmul_left z (t.le_add_left a))))).sub v.above
  refine le_of_mul_le_mul_left ?_ (add_pos p p)
  grw [defect, l.le.tail_le (add_pos p p), mul_sub, e _ (add_pos p p), c.hasMult (q.nsmul t) f _ (add_pos p p),
    min_eq_left (le_add_of_nonneg_left p.le), min_le_left]
  simp only [Lower.vol_nsmul _ q]
  rw [div_add_one (by positivity), div_pow]
  exact le_of_eq (by push_cast; field_simp; ring)

variable [Countable I] [GaussianFoundations.Unbounded (𝒰 : Filter I)] [Serves K F]

theorem exists_field : ∃ (L : Type) (_ : CField L) (j : InPower K F L 𝒰), (∀ x : I → K, UltraPower.mk 𝒰 (coeff F x) ∈ j.hom '' consts L) ∧
    (∀ g, IsSection 𝓜 Q g → ∃ b, j.hom b = UltraPower.mk 𝒰 g) ∧ Fractions fun b => ∃ g, IsSection 𝓜 Q g ∧ UltraPower.mk 𝒰 g = j.hom b := by
  obtain ⟨L, _, j, const, mem, top⟩ := ConstSubfield.exists_generated (UltraPower.map 𝒰 (emb K F)) (s := UltraPower.mk 𝒰 '' {g | IsSection 𝓜 Q g}) (by
    rintro _ ⟨x, -, rfl⟩ g
    choose θ u _ e using fun i => Serves.out (K := K) (F := F) g ∅ (fun _ => x i) (by simp) (by simp)
    refine ⟨UltraPower.mk 𝒰 θ, (Pi.isUnit_iff.2 u).map _, ?_⟩
    rw [UltraPower.map_mk, UltraPower.smul_mk, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun i => e i 0))
  refine ⟨L, _, ⟨j, fun {a} m => ?_⟩, fun x => const.ge ⟨UltraPower.mk 𝒰 x, UltraPower.map_mk ..⟩, fun g s => mem ⟨g, s, rfl⟩, fun a ε e => ?_⟩
  · obtain ⟨x, e⟩ := const.le ⟨a, m, rfl⟩
    obtain ⟨x, rfl⟩ := UltraPower.mk_surjective 𝒰 x
    exact ⟨x, (UltraPower.map_mk ..).symm.trans e⟩
  choose W fill one apt using fun i : (I → Finset F) × ℕ => c.exists_fills_apt (q.nsmul i.2) (nsmul_nonneg z _) i.1
  let Λ (i : (I → Finset F) × ℕ) := vol Y (i.2 • Q) + vol Y (i.2 • Q)
  have late (g : I → F) : ∀ᶠ i in atTop, 0 < i.2 ∧ 0 < Λ i ∧ Apt (single g) (W i) := (eventually_ge_atTop (single g, 1)).mono fun i l =>
    have : 0 < i.2 := l.2
    ⟨this, by simp only [Λ, Lower.vol_nsmul _ q]; positivity, (apt i).mono l.1⟩
  let Mild (g) := Tendsto (fun i => defect 𝓒 g (W i) (Λ i)) atTop (𝓝 0)
  have squeeze {g f} (t : Tendsto f atTop (𝓝 0)) (l : ∀ i, 0 < i.2 → 0 < Λ i → Apt (single g) (W i) → defect 𝓒 g (W i) (Λ i) ≤ f i) : Mild g :=
    squeeze_zero' ((late g).mono fun _ h => defect_nonneg h.2.1) ((late g).mono fun i h => l i h.1 h.2.1 h.2.2) t
  obtain ⟨g, eq, mild⟩ : ∃ g, UltraPower.mk 𝒰 g = j a ∧ Mild g := by
    refine ConstSubfield.adjoin_induction (P := fun a => ∃ g, UltraPower.mk 𝒰 g = j a ∧ Mild g) ?_ (fun a m => ?_) ?_ ?_ ?_ ?_ (top.ge ConstSubfield.mem_top)
    · rintro a ⟨g, ⟨n, s⟩, e⟩ π
      refine ⟨π • g, by rw [mk_copy, e, map_smul], squeeze ?_ fun i p _ => c.defect_le q z pos (a := n) (by simpa using! s.copy fun _ => π) p (fill i)⟩
      simpa [Function.comp_def] using (((((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).add_const 1).pow m).sub_const 1).div_const 2).comp
        (tendsto_atTop_atTop_of_monotone (monotone_snd (α := I → Finset F)) fun n => ⟨(⊥, n), le_rfl⟩)
    · obtain ⟨x, e⟩ := const.le ⟨a, m, rfl⟩
      obtain ⟨x, rfl⟩ := UltraPower.mk_surjective 𝒰 x
      exact ⟨coeff F x, (UltraPower.map_mk ..).symm.trans e, squeeze tendsto_const_nhds fun _ _ p => defect_const p⟩
    · rintro a b ⟨g, e, s⟩ ⟨h, f, t⟩
      exact ⟨g + h, by simp [e, f], squeeze (add_zero (0 : ℝ) ▸ s.add t) fun _ _ p _ => defect_add p⟩
    · rintro a b ⟨g, e, s⟩ ⟨h, f, t⟩
      exact ⟨g * h, by simp [e, f], squeeze (add_zero (0 : ℝ) ▸ s.add t) fun _ _ p _ => defect_mul p⟩
    · rintro a u ⟨g, e, s⟩
      exact (UltraPower.mk_surjective 𝒰 _).imp fun h f => ⟨f, squeeze s fun _ _ p _ =>
        defect_inverse p (by rw [map_mul, e, f, ← map_mul, Ring.inverse_mul_cancel _ u, map_one])⟩
    refine isClosed_of_closure_subset fun a m => (UltraPower.mk_surjective 𝒰 _).imp fun g f => ⟨f, tendsto_order.2
      ⟨fun _ l => (late g).mono fun _ h => l.trans_le (defect_nonneg h.2.1), fun δ d => ?_⟩⟩
    obtain ⟨b, ⟨h, e, t⟩, l⟩ := Metric.mem_closure_iff.1 m _ (half_pos d)
    filter_upwards [late g, t.eventually_lt_const (half_pos d)] with i p t
    grw [defect_near p.2.1 h, map_sub, e, f, ← map_sub, j.rank_map, ← dist_eq_norm]; linarith
  obtain ⟨θ, t, move⟩ := Volume.exists_move (K := K) (F := F) (𝒰 := 𝒰) e
  obtain ⟨i, ⟨-, p, d⟩, small⟩ := ((late g).and (mild.eventually_lt_const (half_pos t))).exists
  have mult := c.hasMult (q.nsmul _) (fill i)
  have v : 0 < vol Y (i.2 • Q) := by simpa [Λ] using p
  obtain ⟨B, κ, o, base, r⟩ := 𝓒.bases (Set.countable_range ![W i, single g * W i ⊔ W i, single g])
  replace r (n) := (r _ (Set.mem_range_self n)).1
  obtain ⟨σ, h⟩ := (move 𝓒 (single g) (W i) (W i) B κ _ _ mult mult v ((one i).trans (le_mul_of_one o _)) (by simpa using ⟨d, (r 2).apart⟩) (r 0) (r 0) (r 1) (by
    have := (mult _ p).trans_le (min_le_left ..)
    have := mul_lt_mul_of_pos_left small p
    simp only [defect, Λ] at *; linarith)).choice
  have ex (n) : ∃ s b, s ∈ sp K ((W i * B) n) ∧ b ∈ sp K ((W i * B) n) ∧
      ((∃ s ∈ sp K ((W i * B) n), ∃ b ∈ sp K ((W i * B) n), IsUnit s ∧ ‖g n * s - b‖ ≤ ε) → IsUnit s ∧ ‖g n * s - b‖ ≤ ε) := by
    by_cases h : ∃ s ∈ sp K ((W i * B) n), ∃ b ∈ sp K ((W i * B) n), IsUnit s ∧ ‖g n * s - b‖ ≤ ε
    exacts [let ⟨s, x, b, y, h⟩ := h; ⟨s, b, x, y, fun _ => h⟩, ⟨0, 0, zero_mem _, zero_mem _, (absurd · h)⟩]
  choose s b ms mb near using ex
  replace h := h.mono fun n ⟨m, u, _, y, l, sub⟩ => near n <| by
    obtain ⟨b, i, _, ⟨t, rfl⟩, eq⟩ := Submodule.mem_sup.1 (sub (subset_span (Finset.mul_mem_mul (Finset.mem_singleton_self _) (Finset.mem_singleton_self _))))
    exact ⟨_, m, b, i, u, by grw [← eq, add_sub_cancel_left, rank_mul_le_left, l]⟩
  have sec {s : I → F} (m : ∀ n, s n ∈ sp K ((W i * B) n)) : IsSection 𝓜 Q s := ⟨_, ((fill i).below.of_sub (.of_base o base (r 0).apart)).of_mem m⟩
  obtain ⟨s', es⟩ := mem ⟨s, sec ms, rfl⟩
  obtain ⟨b', eb⟩ := mem ⟨b, sec mb, rfl⟩
  refine ⟨b', s', ⟨b, sec mb, eb.symm⟩, ⟨s, sec ms, es.symm⟩, isUnit_iff_rank.2 ?_, ?_⟩
  · rw [← j.rank_map, es]
    exact tendsto_nhds_unique (UltraPower.tendsto_rank ..) (tendsto_nhds_of_eventually_eq (h.mono fun _ h => isUnit_iff_rank.1 h.1))
  rw [← j.rank_map, map_sub, map_mul, ← eq, es, eb, ← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank ..) (h.mono fun _ h => h.2)

end Counts
end FormsAsCovers.Graph.JointVariety
