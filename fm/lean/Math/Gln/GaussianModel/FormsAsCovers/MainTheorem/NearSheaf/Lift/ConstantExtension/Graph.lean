import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.NullVectors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.ThickModuleMatrices

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b : Deg H} {s : Y.Ring} {ε : ℝ}

variable (Y) in
structure EvenSiteBaseChange where
  base : X.Over
  change : Change Y.C Y.Fn base.C base.Fn
  embed (s : X.F) : change.hom (Y.embed (Y.change.hom s)) = base.embed (base.change.hom s)
  T : Y.C →+* base.C
  T_ev (c) : T (ev c) = ev (change.j c)
  lies {S : Set Site} {x} : Lies (range odd ∪ S) x → Lies (range odd ∪ S) (T x)

namespace EvenSiteBaseChange
variable (𝕋 : EvenSiteBaseChange Y) (A : Shown M)

def mat : Matrices Y.all 𝕋.base.C A.n := A.R.map 𝕋.T.toNonUnitalRingHom

theorem mat_apply (i j) : (𝕋.mat A).act a b s i j = 𝕋.T (A.R.act a b s i j) := rfl

theorem rk_mat : Mx.rk ((𝕋.mat A).act a b s) = Mx.rk (A.R.act a b s) := Mx.rk_map (φ := 𝕋.T) (by simp) _

def proj (a) := limitMatrix fun _ => (𝕋.mat A).act a a 1

theorem commute_mat {S k} (m : s ∈ Y.all.sec ↑(b - a)) (o : Lies S s) (l : Lies Sᶜ k) (i j) : Commute (ev k) ((𝕋.mat A).act a b s i j) :=
  ((lies_move even l).apart (𝕋.lies (A.lies_act m o i j))
    ((disjoint_halves.mono_left (image_subset_range ..)).sup_right ((disjoint_image_iff even.injective).2 disjoint_compl_left))).commute

theorem pad_eq (Q q) : pad 𝕋.base Q q = 𝕋.change.hom '' pad Y Q q := by
  have e (Y : X.Over) : pad Y Q q = Y.embed '' (Y.change.hom '' (X.chart q.1).variety.pad (Q q.1) q.2.2) := congrArg (Y.embed '' ·) ((X.chart q.1).pad_map ..)
  simp only [e, image_image, 𝕋.embed]

structure Seed where
  h : Deg H
  steady : IsSteady M h
  r : ℝ
  pos : 0 < r
  ξ : I → Fin (A.n h) → 𝕋.base.C
  odd (q i) : Lies (range odd) (ξ q i)
  small (q) : op (od (corner 𝕋.base.C (κ 𝕋.base pos q))) • ξ q = ξ q

theorem op_smul_mulVec {L α β : Type} [Ring L] [Fintype β] (B : Matrix α β L) {k : L} {v : β → L} (h : ∀ j, Commute k (v j)) : (op k • B) *ᵥ v = op k • (B *ᵥ v) := by
  ext; simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc, (h _).eq]

namespace Seed
variable {𝕋 A} (t : 𝕋.Seed A) {q : I} {B : Set Y.Ring} {x : 𝕋.base.Fn × (Fin (A.n b) → 𝕋.base.C)}

def graph (B : Set Y.Ring) (q : I) (b : Deg H) : Submodule 𝕋.base.Cᵐᵒᵖ (𝕋.base.Fn × (Fin (A.n b) → 𝕋.base.C)) :=
  span _ ((fun s => (ev (𝕋.change.hom (Y.fn s)), (𝕋.mat A).act t.h b s *ᵥ t.ξ q)) '' (Y.all.sec ↑(b - t.h) ∩ B))

theorem commute (k i) : Commute (ev k) (t.ξ q i) := ((lies_ev k).apart (t.odd q i) disjoint_halves).commute

theorem exists_small (big : X.IsBig H) (b) (p : 0 < ε) :
    ∃ η > 0, ∀ q y, ‖y‖ ≤ η → ∀ x ∈ t.graph univ q b, ev (𝕋.change.hom y) ∣ x.1 → ∀ i, ‖x.2 i‖ ≤ ε + ε := by
  obtain ⟨η, z, shared⟩ := t.steady.exists_shared big b p
  refine ⟨_, half_pos z, fun q y l x m dvd i => ?_⟩
  obtain ⟨m, k, v, rfl⟩ := Submodule.mem_span_set'.1 m
  choose s mem e using fun α => (v α).2
  simp only [← e, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] at dvd ⊢
  obtain ⟨w, small, near⟩ := exists_relations_nearly_spanned 𝕋.change (Y.fn <| s ·) y (lt_min p (half_pos z))
  let f := Free.comb (C := 𝕋.base.C) fun α => (𝕋.mat A).act t.h b (s α) *ᵥ t.ξ q
  let W := Mx.push 𝕋.T ((Over.shared M t.h b w).map (A.ι b))
  have few : Rk W ⊥ ≤ .ofReal ε := (Rk.anti_right (Submodule.span_le.2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => map_zero _))).trans
    ((Rk_push_le 𝕋.T _ ⊥).trans ((Rk.map_bot ..).trans_le ((Rk.anti_right bot_le).trans (shared w (by linarith [min_le_right ε (η / 2)])))))
  have close : Rk (𝕋.base.Cᵐᵒᵖ ∙ f (k · |>.unop)) W ≤ .ofReal ε := by
    refine le_trans (Rk.mono ((Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_map_of_mem ?_)) (Submodule.map_le_iff_le_comap.2 ?_))
      ((Rk.map_le f ..).trans ((Rk_push_le ev ..).trans (near.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))))
    · exact Submodule.span_mono (image_mono fun c m => by simpa using m) (Free.mem_span_ev (s := (𝕋.change.hom <| Y.fn <| s ·)) (x := (k · |>.unop)) dvd)
    refine Submodule.span_le.2 (forall_mem_image.2 fun x m => Submodule.span_le.2 ?_
      (map_mem_span ev ((ev : 𝕋.base.C →+* _).toAddMonoidHom.compLeft _) (fun _ _ => funext fun _ => map_mul ev ..) m))
    rintro _ ⟨_, ⟨c, dvd, rfl⟩, rfl⟩
    obtain ⟨g, odd, col⟩ := A.exists_columns t.h
    obtain ⟨u, sec, val, eq⟩ := IsOdd.exists_comb (M := M) (mem · |>.1) c
    have : ∑ j, op (t.ξ q j) • (𝕋.T <| A.ι b (Over.mul M t.h b u (g j)) ·) ∈ W := sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span
      ⟨_, ⟨_, Submodule.mem_iSup_of_mem ⟨u, sec, by simpa [val] using dvd⟩ ⟨g j, rfl⟩, rfl⟩, rfl⟩)
    refine (congrArg (· ∈ W) (funext fun i => ?_ : (f fun α => ev (𝕋.change.j (c α))) = _)).mpr this
    simp only [f, eq _ (odd _), Free.comb_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul, map_mul, 𝕋.T_ev, mulVec, dotProduct,
      mat_apply, col (mem _).1, Finset.sum_mul, (t.commute _ _).right_comm]
    exact Finset.sum_comm
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((Rk_img (f (k · |>.unop) i)).ge.trans (le_trans ?_ (((Rk.triangle _ W _).trans (add_le_add close few)).trans_eq
    (ENNReal.ofReal_add p.le p.le).symm)))
  exact le_trans (by rw [Submodule.map_span, image_singleton, Submodule.map_bot]; rfl) (Rk.map_le (.proj i) ..)

theorem cut_mem (m : x ∈ t.graph B q b) : (cut 𝕋.base.C 𝕋.base.Fn (κ 𝕋.base t.pos q) * x.1, x.2) ∈ t.graph B q b := by
  refine (Submodule.span_le (p := (t.graph B q b).comap ((lmul _ _).prodMap .id))).2 ?_ m
  rintro _ ⟨s, m, rfl⟩
  refine (congrArg (· ∈ t.graph B q b) ?_).mpr ((t.graph B q b).smul_mem (op (od (corner _ (κ 𝕋.base t.pos q)))) (Submodule.subset_span ⟨s, m, rfl⟩))
  exact Prod.ext ((commute_evenEmbedding_oddEmbedding ..).eq.symm.trans (congrArg _ (map_oddEmbedding (emb 𝕋.base.C 𝕋.base.Fn) _).symm))
    ((congrArg _ (t.small q).symm).trans ((Mx.lin ((𝕋.mat A).act t.h b s)).map_smul ..))

theorem lim_eq_zero (big : X.IsBig H) {x : I → _} (m : ∀ᶠ q in tripleUltrafilter, x q ∈ t.graph univ q b) (h : IsNullModuloBase 𝕋.change (κ 𝕋.base t.pos) (x · |>.1)) (i) :
    mk₃ (x · |>.2 i) = 0 := norm_le_zero_iff.1 <| le_of_forall_pos_le_add fun e p => le_of_tendsto (tendsto_mk₃ _) <| by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt p 3
  obtain ⟨η, z, small⟩ := t.exists_small big b p
  filter_upwards [m, h _ (lt_min z p)] with q m ⟨y, k, u, v, dvd⟩
  have : ‖(x q).2 i * (1 - k)‖ ≤ _ := small q y (le_min_iff.1 u).1 _ (Submodule.smul_mem _ (op (1 - k)) (t.cut_mem m)) dvd i
  rw [mul_one_sub] at this
  linarith [norm_sub_norm_le ((x q).2 i) ((x q).2 i * k), rank_mul_le_right ((x q).2 i) k, (le_min_iff.1 v).2]

def Sends (σ : I → Y.Fn) (b : Deg H) (v : FreeAmbientModule 𝕋.base t.pos) (w : Fin (A.n b) → 𝕋.base.flat.C) : Prop :=
  ∃ U Q z, X.Near U Q ∧ (∀ q, z q ∈ span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q))) ∧ vec _ t.pos z = v ∧ ∃ x : I → _,
    (∀ q, x q ∈ t.graph {s | Lies (range TestsBoundedBy.odd) s} q b) ∧
      Shares (ev.comp (od.comp 𝕋.change.hom.toRingHom)) (fun q => ev (od (𝕋.change.hom (σ q))) * z q - (x q).1) ∧ (fun i => mk₃ (x · |>.2 i)) = w

variable {t} {σ : I → Y.Fn} {v v' : FreeAmbientModule 𝕋.base t.pos} {w w' : Fin (A.n b) → 𝕋.base.flat.C}

theorem Sends.add : t.Sends σ b v w → t.Sends σ b v' w' → t.Sends σ b (v + v') (w + w') := by
  rintro ⟨U, Q, z, h, m, rfl, x, g, s, rfl⟩ ⟨V, R, z', k, n, rfl, x', g', s', rfl⟩
  have mono {Q R} (l : Q ≤ R) (q) : span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q)) ≤ span _ (ev '' (od '' pad 𝕋.base R q)) :=
    Submodule.span_mono (image_mono (image_mono (image_mono ((𝕋.base.variety _).pad_mono (l _)))))
  exact ⟨_, _, z + z', h.sup k, fun q => add_mem (mono le_sup_left q (m q)) (mono le_sup_right q (n q)), map_add .., x + x', fun q => add_mem (g q) (g' q),
    (s.add s').dvd fun q => dvd_of_eq (by simp only [Pi.add_apply, Prod.fst_add, mul_add, add_sub_add_comm]), funext fun _ => map_add mk₃ ..⟩

theorem Sends.smul (c : 𝕋.base.flat.C) : t.Sends σ b v w → t.Sends σ b (op c • v) (op (regroup⁻¹ • c) • w) := by
  rintro ⟨U, Q, z, h, m, rfl, x, g, s, rfl⟩
  obtain ⟨c, rfl⟩ := mk₃_surjective (R := 𝕋.base.C) c
  exact ⟨U, Q, _, h, fun q => Submodule.smul_mem _ (op (regroup⁻¹ • c q)) (m q), (Free.op_vec ..).symm, _, fun q => Submodule.smul_mem _ (op (regroup⁻¹ • c q)) (g q),
    s.dvd fun q => ⟨emb _ _ (regroup⁻¹ • c q), by rw [sub_mul, mul_assoc]; rfl⟩, funext fun _ => by rw [smul_mk₃]; exact map_mul mk₃ ..⟩

theorem Sends.proj : t.Sends σ b v w → 𝕋.proj A b *ᵥ w = w := by
  rintro ⟨-, -, -, -, -, -, x, g, -, rfl⟩
  have e q : (𝕋.mat A).act b b 1 *ᵥ (x q).2 = (x q).2 := LinearMap.eqOn_span (f := Mx.lin _ ∘ₗ .snd ..) (g := .snd ..)
    (forall_mem_image.2 fun _ m => (mulVec_mulVec ..).trans (congrArg (· *ᵥ _) ((𝕋.mat A).one_mul m.1))) (g q)
  exact (Flat.limitMatrix_mulVec₂ _ (x · |>.2)).trans (by simp only [e])

end Seed
end EvenSiteBaseChange
end FormsAsCovers.Summit.Near
