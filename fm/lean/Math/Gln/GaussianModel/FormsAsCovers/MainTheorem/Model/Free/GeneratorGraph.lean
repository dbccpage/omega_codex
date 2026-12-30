import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SmallImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Sheaf

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound
open Submodule (span)
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} (L : Flat fun _ => M) {a b c h : Deg H} {s t : Y.flat.Fn} {ρ : ℝ}

def act (a b : Deg H) (s : Y.flat.Fn) : L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L.mod.obj b := (L.wide.act a b (Y.wide.of (b - a) s)).hom

theorem act_val (m : s ∈ Y.wideSec ↑(b - a)) (v) : (act L a b s v).1 = (L.limit.act a b s).mulVec v.1 := (L.limit.of_module.comm m v).symm

theorem act_act (m : s ∈ Y.wideSec ↑(b - a)) (n : t ∈ Y.wideSec ↑(c - b)) (v) : act L b c t (act L a b s v) = act L a c (t * s) v :=
  congr($(Tests.Filtration.act_of L.wide m n) v)

theorem act_one (v) : act L a a 1 v = v := Subtype.ext ((act_val L (Y.wide.one_mem_sub a) v).trans ((L.limit.of_module.shows a).fix v))

theorem act_lim {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (k : Y.seq s ∈ Y.wideSec ↑(b - a)) (v) :
    act L a b (Y.seq s) (L.lim a v) = L.lim b fun q => mul M a b (s q) (v q) := Subtype.ext ((act_val L k _).trans (L.act_lim m v))

theorem le_Rk_of_lim {V : I → Submodule Y.Cᵐᵒᵖ (M.obj a)} (g : ∀ q, (V q).FG) {W : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)} (m : ∀ v, (∀ q, v q ∈ V q) → L.lim a v ∈ W)
    (l : ∀ x < ρ, ∀ᶠ q in tripleUltrafilter, x ≤ (Rk (V q) ⊥).toReal) : ρ ≤ (Rk W ⊥).toReal := by
  obtain ⟨n, lt⟩ := ENNReal.exists_nat_gt (L.finite 0 a)
  choose v mem gen using fun q => exists_generators (Y := ⊥) (g q) (n := n) (mod_cast lt.pos) ((Rk.mono_left le_top).trans lt.le)
  refine le_of_forall_lt_imp_le_of_dense fun x k => (ENNReal.ofReal_le_iff_le_toReal (Rk.ne_top _ _)).1 ((ge_of_tendsto (L.tendsto_span fun j => (v · j))
    ((l x k).mono fun q l => ?_)).trans (Rk.mono_left (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => m _ (mem · j)))))
  exact (ENNReal.ofReal_le_of_le_toReal l).trans ((Rk.triangle _ (span _ (.range (v q)) ⊔ ⊥) _).trans_eq (by rw [gen, zero_add, sup_bot_eq]))

variable (n : I → ℕ) (ξ : I → M.obj h)

def Gives (b : Deg H) (z : I → Y.Fn) (w : L.mod.obj b) : Prop :=
  ∃ x : I → Y.Fn × M.obj b, (∀ q, x q ∈ graph M (ξ q) b) ∧ IsNull Y.C tripleUltrafilter n (fun q => z q - (x q).1) ∧ L.lim b (x · |>.2) = w

variable (M) in
structure IsSeed : Prop where
  odd (q : I) : IsOdd M (ξ q)
  small (q : I) : MulOpposite.op (od (corner Y.C (n q))) • ξ q = ξ q

namespace Gives
variable {L n ξ} {z z' x y : I → Y.Fn} {w w' : L.mod.obj b}

theorem congr (e : IsNull Y.C tripleUltrafilter n (z' - z)) : Gives L n ξ b z w → Gives L n ξ b z' w :=
  fun ⟨x, m, k, l⟩ => ⟨x, m, (e.add k).congr fun _ => sub_add_sub_cancel .., l⟩

theorem same (e : mk₃ y = mk₃ x) : Gives L n ξ b (fun q => ev (x q) * z q) w → Gives L n ξ b (fun q => ev (y q) * z q) w :=
  congr ((IsNull.of_small (mk₃_eq_iff.1 e) z).congr fun _ => by rw [map_sub, sub_mul]; rfl)

theorem zero : Gives L n ξ b 0 0 := ⟨0, fun _ => zero_mem _, IsNull.zero.congr fun _ => (sub_self _).symm, map_zero _⟩

theorem sub : Gives L n ξ b z w → Gives L n ξ b z' w' → Gives L n ξ b (z - z') (w - w') := by
  rintro ⟨x, m, k, rfl⟩ ⟨y, m', k', rfl⟩
  exact ⟨x - y, fun q => sub_mem (m q) (m' q), (k.sub k').congr fun _ => sub_sub_sub_comm .., map_sub ..⟩

theorem smul (γ : I → Y.C) : Gives L n ξ b z w → Gives L n ξ b (fun q => z q * emb Y.C Y.Fn (γ q)) (MulOpposite.op (mk₃ γ : Y.flat.C) • w) := by
  rintro ⟨x, m, k, rfl⟩
  exact ⟨fun q => MulOpposite.op (γ q) • x q, fun q => Submodule.smul_mem _ _ (m q), (k.smul (.op <| γ ·)).congr fun _ => smul_sub .., L.lim_smul ..⟩

theorem mul {β : I → Y.Ring} (e : ∀ q, β q ∈ Y.all.sec ↑(c - b)) (wide : Y.seq β ∈ Y.wideSec ↑(c - b)) :
    Gives L n ξ b z w → Gives L n ξ c (fun q => ev (Y.fn (β q)) * z q) (act L b c (Y.seq β) w) := by
  rintro ⟨x, m, k, rfl⟩
  refine ⟨fun q => (lmul Y.C (ev (Y.fn (β q)))).prodMap (Over.mul M b c (β q)).hom (x q), fun q => Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (m q)),
    (k.ev (Y.fn <| β ·)).congr fun _ => mul_sub .., (act_lim L e wide _).symm⟩
  rintro _ ⟨s, rfl⟩
  exact Submodule.subset_span ⟨⟨_, Y.all.mul_mem_sub s.2 (e q)⟩, Prod.ext (by simp only [map_mul]; rfl) (mul_mul s.2 (e q) _).symm⟩

variable (big : X.IsBig H) (steady : IsSteady M h) (seed : IsSeed M n ξ)
include big steady seed

theorem eq_zero : Gives L n ξ b 0 w → w = 0 := by
  rintro ⟨x, m, k, rfl⟩
  have lim := L.tendsto_span fun (_ : Unit) q => (x q).2
  simp only [Set.range_const] at lim
  refine QuaternionForms.saturated_bot (A := Y.flat.C) (le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => le_of_tendsto lim ?_)) (Submodule.mem_span_singleton_self _)
  have half := half_pos (NNReal.coe_pos.2 p)
  obtain ⟨η, z, few⟩ := steady.exists_shared big b half
  filter_upwards [(IsNull.zero.sub k).eventually_lt_const (ENNReal.ofReal_pos.2 (lt_min z half))] with q l
  rw [Pi.sub_apply, sub_sub_cancel] at l
  obtain ⟨y, γ, ly, lγ, e⟩ := exists_of_weight l
  have cuts : graph M (ξ q) b ≤ (graph M (ξ q) b).comap ((lmul Y.C (cut Y.C Y.Fn (n q))).prodMap .id) := Submodule.span_le.2 <| Set.range_subset_iff.2 fun s => by
    refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (Prod.ext ?_ ?_) ((graph M (ξ q) b).smul_mem (MulOpposite.op (od (corner Y.C (n q)))) (Submodule.subset_span ⟨s, rfl⟩)))
    · exact (commute_evenEmbedding_oddEmbedding (Y.fn s) _).symm.eq.trans (congrArg (ev (Y.fn s) * ·) (map_oddEmbedding (emb Y.C Y.Fn) _).symm)
    · exact (congrArg (Over.mul M h b s).hom (seed.small q).symm).trans (LinearMap.map_smul ..)
  have : (x q).2 - MulOpposite.op γ • (x q).2 ∈ shared M h b y := (seed.odd q).mem_shared (cuts (sub_mem (m q) (Submodule.smul_mem _ (.op γ) (m q)))) (mem_fat_iff_ev_dvd.1 e)
  grw [Rk.triangle _ (shared M h b y), Rk_span_le_norm this, few y (lt_min_iff.1 ly).1.le, (lt_min_iff.1 lγ).2, ← ENNReal.ofReal_add half.le half.le]; simp

theorem eq_act {w'} (m : mk₃ x ∈ Y.wideSec ↑(c - b)) (k : Gives L n ξ b z w) (l : Gives L n ξ c (fun q => ev (x q) * z q) w') : w' = act L b c (mk₃ x) w := by
  refine sub_eq_zero.1 (QuaternionForms.saturated_bot (A := Y.flat.C) (le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)) (Submodule.mem_span_singleton_self _))
  obtain ⟨δ, thin, pos : 0 < δ⟩ := ((steady.kernels c ε p).and eventually_mem_nhdsWithin).exists
  obtain ⟨e, deg⟩ : ∃ e : Deg H, e - c = (δ / 2) • (convex P).polar H := ⟨_, add_sub_cancel_left ..⟩
  have u : X.IsBig ↑(e - c) := deg ▸ big.smul (half_pos pos)
  obtain ⟨τ, β, mτ, mβ, unit, eq⟩ := exists_left u.convex u.pos m
  rw [← Submodule.coe_add, sub_add_sub_cancel'] at mβ
  have wide := seq_mem mτ u.convex
  have one := (l.mul mτ wide).congr (z' := fun q => ev (Y.fn (τ q) * x q) * z q) (IsNull.zero.congr fun _ => by simp only [map_mul, mul_assoc, sub_self])
  have zero := (one.same (y := (Y.fn <| β ·)) (eq.symm.trans (map_mul mk₃ (Y.fn <| τ ·) x).symm)).sub (k.mul mβ (eq ▸ Y.wide.mul_mem_sub m wide))
  rw [sub_self, ← eq, ← act_act L m wide, ← map_sub] at zero
  refine (Rk.mono_left (X' := (act L c e (Y.seq τ)).ker) ((Submodule.span_singleton_le_iff_mem ..).2 (zero.eq_zero big steady seed))).trans ?_
  have := L.le_rank (r := ε) big (fun _ => steady.plain.isOver c) (half_pos pos) u.convex (.of_forall fun _ => by rwa [deg, ← add_smul, add_halves]) wide unit
  rw [← L.limit.of_module.reach wide, ← sub_le_iff_le_add'] at this
  rw [zero_add, ← ENNReal.toReal_le_toReal (Rk.ne_top _ _) (by simp)]
  exact (ker_eq (M := L.wide) (Rk.ne_top _ _)).trans_le this

end Gives
end FormsAsCovers.Summit.Free
