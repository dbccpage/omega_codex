import Gln.GaussianModel.RankTwo.Descent.Classes.Order
import Gln.GaussianModel.RankTwo.Descent.Frames.AuxiliarySystemProducts
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.StableLoads
import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.TameSubsheaves

noncomputable section
namespace RankTwoForms.Falls
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent
open Maass.Varieties (quot)
open Maass.Varieties.Growth (Fills Small IsLine)

variable {C A : Ground} (e : C.Hom A) {ε : ℝ}

abbrev gaussChangeFamily : Changes C.S.V.family A.S.V.family := (Algebraicity₂.Gauss.change e).family

theorem baseFamily_sys (X) : (gaussChangeFamily e).sys X = fun n => Fun.sys e.emb.toPoint (X n) := funext fun n => congrFun (Algebraicity₂.Gauss.change_sys e) (X n)

theorem baseFamily_sys_mul (X Y) : (gaussChangeFamily e).sys (X * Y) = (gaussChangeFamily e).sys X * (gaussChangeFamily e).sys Y := by ext1; simp [baseFamily_sys, funSys_mul]

section
open Varieties Growth
variable {X P Z K : ℕ → Sys (Fun A.k)} {Y : ℕ → (Fun A.k).Sub Unit} {Λ c w u σ δ θ x : ℝ}
local notation "𝓖" => Variety.family (Surf.V (Ground.S A))

theorem exists_isPad_baseFamily (x : (𝓖).Over X) (l : 0 ≤ Λ) (h : (𝓖).hull X Λ < c) (p : 0 < ε) : ∃ T κ a, C.S.V.family.Over T ∧ Small 𝓖 ε ((gaussChangeFamily e).sys T) ∧
    (𝓖).IsPad ((gaussChangeFamily e).sys T) κ a ∧ (𝓖).hullIn ((gaussChangeFamily e).sys T * X) κ Λ < c := by
  obtain ⟨z, z0, small, lt⟩ := (eventually_mem_nhdsWithin.and ((eventually_le_nhds p).filter_mono nhdsWithin_le_nhds |>.and
    (((tendsto_hullAt x l).comp (ContinuousWithinAt.tendsto_nhdsWithin (f := fun (z : ℝ) (_ : Fin 2) => z) (s := .Ioi 0) (x := 0) (Continuous.continuousWithinAt (by fun_prop))
      fun _ p _ => p)).eventually_lt_const h))).exists
  obtain ⟨q, late, k⟩ := exists_auxiliarySystem_of_terms (fun _ : Unit => x) z0
  choose T t using fun n => have := C.S.V.pads_neBot z0
    (((Algebraicity₂.Gauss.change e).tendsto_pads z0).eventually (mul_one z ▸ late n :) |>.and (C.S.V.pads_over z)).exists
  obtain ⟨pad, -, eq⟩ := k _ _ fun n => (t n).1
  exact ⟨fun n => (T n).1, _, _, .of_forall fun n => (t n).2.1, small_box pad.box fun _ => small, pad, (eq () Λ l).trans_lt lt⟩

theorem exists_fills_baseFamily (p : (𝓖).Rational P) (z : (𝓖).Over Z) (t : Tendsto (fun n => (Z n).rank / (Z n).size) (𝓖).𝒰 (𝓝 w)) (w0 : 0 < w) (l : 0 < Λ)
    (u0 : 0 ≤ u) (h : (𝓖).hull (P * Z) Λ < c) (ε0 : 0 < ε) : ∃ T K σ δ, C.S.V.family.Over T ∧ Small 𝓖 ε ((gaussChangeFamily e).sys T) ∧
      Fills 𝓖 ((gaussChangeFamily e).sys T * P) Z K σ δ ∧ 0 ≤ δ ∧ (𝓖).hull P u + Λ * δ ≤ σ * (𝓖).hull K u + w * c := by
  obtain ⟨T, κ, a, old, small, pad, lt⟩ := exists_isPad_baseFamily e (p.over.mul z) l.le h ε0
  use T; generalize (gaussChangeFamily e).sys T = T at small pad lt ⊢
  have o := small.rational.over.mul p.over
  obtain ⟨K, k⟩ := skolem.1 ((o.and z).mono fun n h => exists_sections h.1 h.2 (mul_pos l (pad.unit_pos n)).le)
  obtain ⟨δ, k⟩ := skolem.1 k
  have e0 := ((𝓖).lim_mem (k.mono fun _ h => h.1)).1
  have te := (𝓖).tendsto_lim (k.mono fun _ h => h.1)
  have ts := (𝓖).tendsto_lim (f := fun n => (K n).rank / (((T * P) n).rank * (Z n).size)) (a := 0) (b := 2) <| by
    filter_upwards [k, o, z] with n k o z
    have := mul_pos o.pos (size_pos z)
    exact ⟨div_nonneg (Sys.rank_nonneg _) this.le, (div_le_iff₀ this).2 (by linarith [(k.2.1.mono k.1.2).rank_le, mul_pos o.pos z.pos])⟩
  obtain ⟨g, g0, gap⟩ := exists_pos_mul_lt (mul_pos w0 (sub_pos.2 lt)) Λ
  refine ⟨K, _, (𝓖).lim δ + g, old, small, ⟨small.rational.mul p, z, ?_, ts⟩, by positivity, ?_⟩
  · filter_upwards [k, te.eventually_le_const (lt_add_of_pos_right _ g0)] with n k using k.2.1.mono
  have v : (𝓖).Over fun n => triv (Z n) := z.mono fun _ => over_triv
  have := pad.hull_le_sub (K := K) (c := w * c - Λ * ((𝓖).lim δ + g)) (p.over.mul v) u0 ?_ (ts.congr (by simp [mul_assoc]))
  · linarith [(covers_mul p.over v).hull_le (p.over.mul v) p.over u0]
  filter_upwards [k, o, z, (((tendsto_hullIn (small.rational.over.mul (p.over.mul z)) pad.unit_pos l.le).mul t).sub (te.const_mul Λ)).eventually_le_const
    (u := w * c - Λ * ((𝓖).lim δ + g)) (by linarith)] with n k o z b
  simp only [Pi.mul_apply, ← mul_assoc (T n)] at k o b ⊢
  refine ⟨k.2.1.isSub, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (pad.unit_pos n).le) (Sys.rank_nonneg _))⟩
  have := size_pos z
  have := pad.unit_pos n
  rw [Sys.size_mul, Sys.rank_mul, size_triv, rank_triv, eq_sub_of_add_eq k.2.2]
  field_simp

theorem exists_multiplicity_truncation_baseFamily (f : Fills 𝓖 P Z K σ δ) (l : 0 ≤ Λ) (u0 : 0 ≤ u) (ε0 : 0 < ε) : ∃ T X s, C.S.V.family.Over T ∧ Small 𝓖 ε ((gaussChangeFamily e).sys T) ∧
    Fills 𝓖 ((gaussChangeFamily e).sys T * P) Z X s δ ∧ s * (Λ - (𝓖).hull X Λ) ≤ ε ∧ s * (u - (𝓖).hull X u) + (u - Λ) * (σ - s) ≤ σ * (u - (𝓖).hull K u) := by
  obtain rfl | s0 := f.nonneg.eq_or_lt
  · have : (gaussChangeFamily e).sys 1 = 1 := by ext1; simp [baseFamily_sys]
    exact ⟨1, K, 0, .one, this ▸ small_box .one fun _ => ε0.le, by simpa [this], by simp [ε0.le]⟩
  have k := (f.pieces.choose_spec.1 s0).over
  obtain ⟨T, κ, a, old, small, pad, lt⟩ := exists_isPad_baseFamily e k l (lt_add_of_pos_right _ (div_pos ε0 s0)) ε0
  use T; generalize (gaussChangeFamily e).sys T = T at small pad lt ⊢
  have o := small.rational.over.mul k
  obtain ⟨X, m⟩ := skolem.1 (Eventually.mono o fun n o => Sys.exists_minimiser o.source (mul_nonneg l (pad.unit_pos n).le))
  obtain ⟨s, share⟩ : ∃ s, Tendsto (fun n => (X n).rank / (T n * K n).rank) (𝓖).𝒰 (𝓝 s) := ⟨_, (𝓖).tendsto_lim (a := 0) (b := 1) (m.mono fun n h =>
    ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ h.1.rank_le (Sys.rank_nonneg _)⟩)⟩
  have key {u} (u0 : 0 ≤ u) : (𝓖).hull K u ≤ s * (𝓖).hull X u + ((𝓖).hullIn (T * K) κ Λ - s * Λ) := le_of_forall_pos_le_add fun ε p => by
    rw [add_assoc]
    refine pad.hull_le_sub k u0 ?_ share
    filter_upwards [m, o, ((tendsto_hullIn o pad.unit_pos l).sub (share.mul_const Λ)).eventually_le_const (lt_add_of_pos_right _ p)] with n m o h
    have := pad.unit_pos n
    have : 0 < (T n * K n).rank := o.pos
    have le := m.2.1.symm.trans (o.raw_eq_rank_mul_hull _)
    rw [Pi.mul_apply] at h le
    exact ⟨m.1, by linear_combination (norm := (apply le_of_eq; field)) le + κ n * (T n * K n).rank * h⟩
  refine ⟨X, σ * s, old, small, ⟨small.rational.mul f.left, f.right, ?_, (f.share.mul share).congr' ?_⟩, ?_, ?_⟩
  · filter_upwards [f.sections, m, small.rational.over] with n a b c using (a.mul c).sub b.1
  · filter_upwards [k] with n k
    have := k.pos
    simp only [Pi.mul_apply, Sys.rank_mul]; field_simp
  · rw [mul_assoc, ← le_div_iff₀' s0]; linarith [key l]
  · linear_combination σ * (key u0 + hullIn_le o pad.unit_pos l)

theorem exists_count (y : (𝓖).Subsheaf Y) (w0 : 0 < (𝓖).corank Y) (x0 : 0 < x) (t0 : 0 < θ) (t1 : θ < 1) : ∃ T G K σ δ, C.S.V.family.Over T ∧
    Small 𝓖 ((1 - θ) * θ + θ) ((gaussChangeFamily e).sys T) ∧ C.S.V.family.Box G (fun _ => x) ∧ HasRoots C.S.V.family G (fun _ => x) ∧
      Fills 𝓖 ((gaussChangeFamily e).sys T * (gaussChangeFamily e).sys G) (quot Y) K σ δ ∧ 0 ≤ δ ∧
        x * ((1 - θ / 2) * (2 * σ * x - σ * (𝓖).dot (𝓖).rulings ((𝓖).cls K) + 2 * (θ * x) * (1 - (𝓖).corank Y - σ + 2 * δ))) ≤
          x * ((1 + θ / 2) * (𝓖).dot (𝓖).rulings ((𝓖).chern Y)) + 2 * θ := by
  obtain ⟨G, box, line⟩ := exists_box_line C.S.V.family (a := fun _ => x) fun _ => x0.le
  have g := (gaussChangeFamily e).box box
  have z := y.rational w0
  have b0 := sub_pos.2 t1
  obtain ⟨T, K, σ, δ, o, t, f, d0, count⟩ := exists_fills_baseFamily e (Λ := (1 + θ) ^ 2 * x ^ 2) g.even.rational z.over (Sheaf.tendsto_share Y) w0 (by positivity)
    (sq_nonneg x) (lt_add_of_pos_right _ t0) t0
  obtain ⟨T', X, s, o', t', f', low, high⟩ := exists_multiplicity_truncation_baseFamily e (Λ := (1 - θ) ^ 2 * x ^ 2) f (by positivity) (sq_nonneg x) (mul_pos b0 t0)
  refine ⟨T' * T, G, X, s, δ, o'.mul o, baseFamily_sys_mul e .. ▸ t'.mul t, box, box.even.deg_eq ▸ line.roots, by rwa [baseFamily_sys_mul, mul_assoc], d0, ?_⟩
  have chord : s * ((𝓖).hull X ((1 - θ) ^ 2 * x ^ 2) + (1 - θ) * (𝓖).hull X (x ^ 2)) ≤ s * ((1 - θ) * (1 - θ + 1) / 2 * (x * (𝓖).dot (𝓖).rulings ((𝓖).cls X))) := by
    obtain rfl | s0 := f'.nonneg.eq_or_lt
    exacts [by simp, mul_le_mul_of_nonneg_left (by
      simpa [g.cls_cube.1] using (f'.pieces.choose_spec.1 s0).chord (.cls _) g.cls_cube.2 (by positivity) b0 (sub_le_self _ t0.le)) s0.le]
  replace chord : s * (1 - θ) * x ^ 2 - θ + s * (𝓖).hull X (x ^ 2) ≤ (1 - θ / 2) * (s * (x * (𝓖).dot (𝓖).rulings ((𝓖).cls X))) :=
    le_of_mul_le_mul_left (by linarith) b0
  rw [Sheaf.hull_box g (sq_nonneg x), g.cls_cube.2, min_self] at count
  rw [Varieties.chern, map_smul, dot_rulings_cls z, smul_eq_mul]
  linear_combination chord + high + count + (𝓖).corank Y * g.cost_hull_mul_sub_le_deg z t0.le + θ * corank_le_one (𝓕 := 𝓖) Y +
    (1 - θ) ^ 2 * x ^ 2 * f.le (Sheaf.tendsto_share Y) + 2 * θ ^ 2 * x ^ 2 * d0

theorem hasRoots_baseFamily {G a} (h : HasRoots C.S.V.family G a) : HasRoots 𝓖 ((gaussChangeFamily e).sys G) a := fun l p => by
  obtain ⟨V, E, v, z, rfl⟩ := h l p
  refine ⟨_, _, (gaussChangeFamily e).even v, (gaussChangeFamily e).even z, ?_⟩
  rw [baseFamily_sys_mul]; congr 1; ext1; simp [baseFamily_sys, funSys_eq]

end

open Surf
variable {Y : (Fun A.k).Sub Unit}

theorem proj_chern (Y : (Fun A.k).Sub Unit) : A.S.proj (A.S.V.family.chern fun _ => Y) = A.S.poles Y := by
  rw [poles_eq_chern, Varieties.chern, map_smul, Varieties.corank_family]; exact congrArg _ (proj_cls ..)

@[simp] theorem proj_rulings (A : Ground) : A.S.proj A.S.V.family.rulings = (1, 0) := by
  rw [Varieties.rulings, map_sum]; ext i <;> simp; fin_cases i <;> simp

theorem dot_one_proj (ξ) : dot (1, 0) (A.S.proj ξ) = A.S.V.family.dot A.S.V.family.rulings ξ := by simp [Varieties.dot_rulings, add_comm]

structure Opposite (Y : (Fun A.k).Sub Unit) (ε : ℝ) where
  (T G : ℕ → Sys (Fun C.k))
  K : ℕ → Sys (Fun A.k)
  (σ δ x t : ℝ)
  rational : C.S.V.family.Rational T
  small : A.S.proj (A.S.V.family.cls ((gaussChangeFamily e).sys T)) ≼ t • (1, 0)
  box : C.S.V.family.Box G fun _ => x
  roots : Varieties.Growth.HasRoots C.S.V.family G fun _ => x
  fills : Fills A.S.V.family ((gaussChangeFamily e).sys (T * G)) (quot fun _ => Y) K σ δ
  δ_le : δ ≤ ε
  near : |σ - rk Y| ≤ ε
  le : A.S.poles Y + σ • A.S.proj (A.S.V.family.cls K) ≼ (σ * x + t) • (1, 0)
  degree : 2 * (σ * x + t) ≤ dot (1, 0) (A.S.poles Y + σ • A.S.proj (A.S.V.family.cls K)) + ε

theorem nonempty_opposite (y : A.S.V.Subsheaf Y) (lt : rk Y < 1) (p : 0 < ε) : Nonempty (Opposite e Y ε) := by
  replace y := Varieties.subsheaf_family_iff.2 y
  obtain ⟨g, g0, move⟩ := y.exists_chern_le (ε := ε / 4) (by positivity)
  have d0 : 0 ≤ dot (1, 0) (A.S.poles Y) := (A.S.nef_rulings zero_le_one).dot_nonneg (nef_poles Y)
  obtain ⟨τ, τ1, big⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.atTop_mul_const (lt_min g0 p)).eventually_ge_atTop (dot (1, 0) (A.S.poles Y) + ε))).exists
  obtain ⟨θ, t0, t1, small⟩ := ((eventually_lt_nhds one_pos).and (ContinuousAt.eventually_lt (f := fun θ : ℝ => (1 + θ / 2) * dot (1, 0) (A.S.poles Y) + 2 * θ)
    (g := fun θ => (1 - θ / 2) * (dot (1, 0) (A.S.poles Y) + ε / 2 - 2 * ((1 - θ) * θ + θ))) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨x, rfl⟩ : ∃ x, τ = θ * x := ⟨τ / θ, by field_simp⟩
  have x1 : 1 ≤ x := by nlinarith
  obtain ⟨T, G, K, σ, δ, o, t, box, roots, f, δ0, count⟩ := exists_count e y (by simpa) (one_pos.trans_le x1) t0 t1
  obtain ⟨X, s, near, le⟩ := Varieties.Sheaf.exists_span f (hasRoots_baseFamily e roots) t.rational
  have rank := f.le (Varieties.Sheaf.tendsto_share _)
  rw [← dot_one_proj, ← dot_one_proj, proj_chern] at count
  rw [Varieties.corank_family] at count near rank
  replace count := le_of_mul_le_mul_left ((le_of_mul_le_mul_left (count.trans (by nlinarith)) (one_pos.trans_le x1)).trans small.le) (by linarith)
  have top := proj_mono t.le
  replace le := (proj_mono le).trans (map_add A.S.proj .. ▸ (IsNefLe.refl _).add top)
  simp only [map_add, map_smul, Roofs.cls_box ((gaussChangeFamily e).box box), proj_rulings] at le top
  generalize (1 - θ) * θ + θ = η at *
  have pos := (le.right (nef_proj (Varieties.nef_chern X))).dot (A.S.nef_rulings zero_le_one)
  simp only [dot_add_right, dot_smul_right, show dot ((1, 0) : A.S.SystemClass₂) (1, 0) = 2 by norm_num] at pos
  have ⟨a, b⟩ := le_min_iff.1 (le_of_mul_le_mul_left (b := 1 - (1 - rk Y) - σ + 2 * δ) (le_trans (by rw [id]; linarith) big) (one_pos.trans_le τ1))
  have low := proj_le (move X s (near.trans a))
  rw [proj_chern, map_add, map_smul, proj_rulings] at low
  exact ⟨T, G, K, σ, δ, x, η + ε / 4, ((gaussChangeFamily e).rational_iff o).1 t.rational,
    (top.add ((A.S.nef_rulings zero_le_one).smul (t := ε / 4) (by positivity)).nonneg).congr (by module), box, roots, baseFamily_sys_mul e .. ▸ f, by linarith,
    abs_le.2 ⟨by linarith, by linarith⟩, (low.add le).congr (by module), by rw [dot_add_right, dot_smul_right]; nlinarith⟩

theorem exists_opposite {α : A.S.SystemClass₂} (n : Nef α) (p : 0 < ε) : ∃ β a, α ≼ β ∧ Nef ((a, 0) - β) ∧ ∀ i, β.1 i ≤ α.1 i + ε := by
  obtain ⟨X, x, near⟩ := n.exists_near (t := ε / 32) (by positivity)
  obtain ⟨N, B, rfl⟩ := X.exists_rep
  obtain ⟨c, f, r, y⟩ := fixed_sys.1 x
  obtain ⟨O⟩ := nonempty_opposite A.id y (by linarith [excess_eq_rank_sub_rank_inf₂ N B, rk_le_one N]) (mul_pos r (half_pos p))
  have le := O.le; have deg := O.degree
  have k := (nef_proj (Varieties.Nef.cls (𝓕 := A.S.V.family) O.K)).smul O.fills.nonneg
  rw [poles_kernel c f] at le deg
  rw [← dist_eq_norm] at near
  generalize O.σ • A.S.proj (A.S.V.family.cls O.K) = κ, O.σ * O.x + O.t = t at le deg k
  obtain ⟨t, rfl⟩ : ∃ s, t = exc N B * s := ⟨t / exc N B, by field_simp⟩
  replace k := k.smul (inv_pos.2 r).le
  obtain ⟨κ, rfl⟩ : ∃ s, κ = exc N B • s := ⟨_, (smul_inv_smul₀ r.ne' κ).symm⟩
  have l : α ≼ (fun _ => t + ε / 8, 0) - κ := le_of_dot_le fun γ m => by
    have a : dot γ (A.S.cls (sys N B) + κ) ≤ dot γ (t • (1, 0)) := le_of_mul_le_mul_left (by simpa only [← smul_add, mul_smul, dot_smul_right] using le.dot m) r
    simp at a ⊢; linarith [dot_le_of_near m ((dist_comm ..).trans_le near.le)]
  refine ⟨_, fun _ => t + ε / 8, l, by simpa [r.ne'] using k, ?_⟩
  replace deg : 2 * t ≤ dot (1, 0) (A.S.cls (sys N B) + κ) + ε / 2 := le_of_mul_le_mul_left (by rw [← smul_add, dot_smul_right] at deg; linarith) r
  have a := dot_le_of_near (A.S.nef_rulings zero_le_one) near.le
  have b := l.fst 0; have c := l.fst 1
  simp at a b c deg ⊢; constructor <;> linarith

end RankTwoForms.Falls
