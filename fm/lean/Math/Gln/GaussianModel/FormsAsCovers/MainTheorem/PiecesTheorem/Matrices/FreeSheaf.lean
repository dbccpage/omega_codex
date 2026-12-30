import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.MatrixInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ClosedPolynomials

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over RamanujanBound Matrix
open Free (act act_act)
open Submodule (span)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α : Type} [OpField K] [OpField F] [Fintype α] {u v w : ℝ × ℝ} {δ ε : ℝ} {Z : Set Site}

theorem lies_of_const [Consts K F] [Serves K F] {J : Site ↪ Site} (d : Disjoint (.range J) Z) {x : F} (h : ∀ c : K, Lies Zᶜ c → Commute (emb K F c) x) : Lies Z x := by
  obtain ⟨T, c, o⟩ := exists_lies x
  refine ⟨T ∩ Z, Set.inter_subset_right, c.mono Set.inter_subset_left, fun g fix => ?_⟩
  obtain ⟨θ, u, l, e⟩ := Serves.out (K := K) g _ (fun _ => x) (c.mono Set.inter_subset_left) fix
  obtain ⟨k, same, l⟩ := Free.exists_into c l J
  refine (u.map (emb K F)).mul_left_injective ((show emb K F θ * x = _ * emb K F θ from e 0).symm.trans (MulAction.injective k ?_))
  simp only [smul_mul', o.fixed same, ← map_smul (emb K F) k, (h _ (l.mono (Set.union_subset (fun _ m n => m.2 ⟨m.1, n⟩) d.subset_compl_right))).eq]

theorem exists_rep {J : Site ↪ Site} (sub : .range J ⊆ Z) {x : Up F} (o : Lies Z x) : ∃ a, Lies Z a ∧ mk₃ a = x := by
  obtain ⟨U, le, count, o⟩ := o.exists_countable
  obtain ⟨g, fix, l⟩ := Free.exists_into count (Nominal.lies (rep x)) J
  exact ⟨_, l.mono (Set.union_subset (Set.inter_subset_left.trans le) sub), (smul_mk₃ g _).symm.trans (by rw [mk_rep, o.fixed fix])⟩

theorem lies_mk₃ {a : I → F} (h : ∀ q, Lies Z (a q)) : Lies Z (mk₃ a) := (lies_pi.2 h).of fun g e => (smul_mk₃ g a).trans (congrArg _ e)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a b c o : Deg H} {M : Y.Mod H} {k : ℕ}

namespace NearSectionPair
variable {S : Exchange Y.C F} (T : NearSectionPair H S) (L : Flat fun _ => M) {𝒪 : Order Y.C F} {x : AmbientSpace Y.C F}

local notation "𝐂" => (Up (Over.C Y))ᵐᵒᵖ

theorem one_mem (l : a.1 ≤ b.1) : 1 ∈ Y.wideSec ↑(b - a) := Y.wide.one (sub_nonneg.2 l)

theorem isFree_one (l : a.1 ≤ b.1) : T.IsFree a b 1 := ⟨fun _ => Y.all.one (sub_nonneg.2 l), .of_fixed smul_one⟩

theorem lim_one (l : a.1 ≤ b.1) (v x) : ((T.isFree_one l).maps M).lim L v x = act L _ _ 1 x := by
  rw [Maps.lim_ofSeq L _ _ (Y.seq.map_one.symm ▸ one_mem l), Y.seq.map_one]

theorem sends_of {ξ : I → M.obj o} (g : IsGood S ξ) (e : o + T.deg v = b) (m : x ∈ S.O v) : T.Sends L ξ x (T.π L ξ b x) := e ▸ T.sends L g m

variable {T L} in
theorem Sends.eq_one {ξ : I → M.obj o} (g : IsGood S ξ) (l : a.1 ≤ b.1) {y : L.mod.obj a} {z : L.mod.obj b} (p : T.Sends L ξ x y) (q : T.Sends L ξ x z) : z = act L a b 1 y := by
  rw [p.eq_act g (s := 1) (w' := z) ((map_one (up T.ι)).symm ▸ one_mem l) (by rwa [one_smul]), map_one]

variable (M) in
structure Seed where
  δ : ℝ
  mem : δ ∈ Set.Ioc 0 1
  ξ : I → M.obj (T.deg (δ, δ))
  good : IsGood S ξ

structure IsLine : Prop where
  dim {v : ℝ × ℝ} : 0 ≤ v → dim M (T.deg v) = area v
  generates {v : ℝ × ℝ} : 0 < v.1 → 0 < v.2 → T.Generates L (T.deg v)
  injective {v w : ℝ × ℝ} : 0 ≤ v → v ≤ w → Function.Injective (act L (T.deg v) (T.deg w) 1)

variable {T L}

namespace Seed
variable (s : T.Seed M) (l : 1 ≤ u)

def letter : T.Letter M (T.deg u) := (T.plain s.good).map ((T.isFree_one (T.mono ((Prod.mk_le_mk.2 ⟨s.mem.2, s.mem.2⟩).trans l))).maps M)

include l in
theorem sends (m : x ∈ S.O v) : T.Sends L s.ξ x (T.π L s.ξ (T.deg u + T.deg v) x) := T.sends_of L s.good (v := u - (s.δ, s.δ) + v) (by simp only [map_add, map_sub]; abel)
  (S.O_mono (le_add_of_nonneg_left (sub_nonneg.2 ((Prod.mk_le_mk.2 ⟨s.mem.2, s.mem.2⟩).trans l))) m)

theorem π_letter (m : x ∈ S.O v) : (s.letter l).π L v x = T.π L s.ξ _ x :=
  have k := T.mono ((Prod.mk_le_mk.2 ⟨s.mem.2, s.mem.2⟩).trans l)
  (Maps.lim_trans ..).trans <| (T.lim_one L k ..).trans <| (congrArg _ (Maps.lim_id ..)).trans ((T.sends L s.good m).eq_one s.good (add_le_add k le_rfl) (s.sends l m)).symm

theorem isOdd : (s.letter l).IsOdd L := fun _ _ m => s.π_letter l m ▸ s.sends l m

theorem low (m : x ∈ S.O (v - (s.δ, s.δ))) : x ∈ S.O v := S.O_mono (sub_le_self _ (Prod.mk_le_mk.2 ⟨s.mem.1.le, s.mem.1.le⟩)) m

theorem sends_low (m : x ∈ S.O (v - (s.δ, s.δ))) : T.Sends L s.ξ x (T.π L s.ξ (T.deg v) x) := T.sends_of L s.good (by rw [map_sub, add_sub_cancel]) m

variable (L) in
def val (v : ℝ × ℝ) (x : AmbientSpace Y.C F) : PermutationTwist S.γ (L.mod.obj (T.deg v)) := T.π L s.ξ _ (S.Θ x)

theorem ψ_letter (m : x ∈ S.O (v - (s.δ, s.δ))) : (s.letter l).ψ L v x = PermutationTwist.map _ (act L (T.deg v) (T.deg u + T.deg v) 1) (s.val L v x) :=
  (Letter.val_ψ L _ (s.low m)).trans <| (s.π_letter l (S.Θ_mem (s.low m))).trans <|
    (s.sends_low (S.Θ_mem m)).eq_one s.good (le_add_of_nonneg_left (T.nonneg (zero_le_one.trans l))) (s.sends l (S.Θ_mem (s.low m)))

theorem val_smul (m : x ∈ S.O (v - (s.δ, s.δ))) (c : Up Y.C) : s.val L v (op c • x) = op c • s.val L v x := by
  have k {b} (e : T.deg (s.δ, s.δ) + T.deg (v - (s.δ, s.δ)) = b) : T.π L s.ξ b (S.Θ (op c • x)) = op (S.γ • c) • T.π L s.ξ b (S.Θ x) := by
    subst e; rw [S.Θ_smul m, T.π_smul L s.good (S.Θ_mem m)]
  exact k (by rw [map_sub, add_sub_cancel])

end Seed

variable (L) in
def graph (g : T.Seed M → Up F) (v : ℝ × ℝ) : Submodule 𝐂 (PermutationTwist S.γ (L.mod.obj (T.deg v)) × AmbientSpace Y.C F) :=
  span _ {p | ∃ (s : T.Seed M) (x : _), x ∈ S.O (v - (s.δ, s.δ)) ∧ (s.val L v x, g s • x) = p}

instance {N : Type} [AddCommGroup N] [Module Kᵐᵒᵖ N] [IsLat K N] (g : 𝔖) : IsLat K (PermutationTwist g N) := by
  obtain ⟨n, l⟩ := ENNReal.exists_nat_gt (Rk_ne_top (A := K) (M := N) Module.Finite.fg_top ⊥)
  obtain ⟨i, p, e⟩ := IsLat.exists_split (A := K) (M := N) (N := Fin n → K) (by simpa [Rk_top_pi] using l.le)
  exact .of_split (N := Fin n → K) (⟨⟨fun x j => g⁻¹ • x j, fun _ _ => funext fun _ => smul_add ..⟩, fun c x => funext fun _ => (smul_mul' ..).trans (congrArg _ (inv_smul_smul g c.unop))⟩ ∘ₗ PermutationTwist.map g i)
    (PermutationTwist.map g p ∘ₗ ⟨⟨fun x j => g • x j, fun _ _ => funext fun _ => smul_add ..⟩, fun _ _ => funext fun _ => smul_mul' ..⟩) fun x => (congrArg p (funext fun _ => smul_inv_smul ..)).trans (e x)

variable (S L) in
theorem Rk_row (a) : Rk (⊤ : Submodule 𝐂 (PermutationTwist S.γ (L.mod.obj a))) ⊥ = .ofReal (dim M a) := by
  rw [← tendsto_nhds_unique (L.tendsto_dim a) tendsto_const_nhds]
  exact (PermutationTwist.Rk_sub S.γ (⊤ : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) ⊥).trans (ENNReal.ofReal_toReal (Rk_ne_top Module.Finite.fg_top _)).symm

variable [Serves Y.C F] (l : 1 ≤ u)

theorem graph_zero (A : T.Frame L 𝒪 (T.deg u) 1) {p} (m : p ∈ graph L (fun s : T.Seed M => A.G (s.letter l) 0) v) (z : p.1 = 0) : p.2 = 0 := by
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 m
  choose s x m e using fun i => (y i).2
  simp only [← e, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] at z ⊢
  refine .trans (Finset.sum_congr rfl fun i _ => (smul_comm ..).symm) (congrFun (A.coords.obeys.eq_zero (T.isRow L _) (v := v) (e := fun i => (s i).letter l) (x := fun i => c i • x i)
    (fun i _ => Submodule.smul_mem _ _ ((s i).low (m i))) ?_) 0)
  rw [Letters.sum_apply]
  refine .trans ?_ ((congrArg (PermutationTwist.map S.γ (act L (T.deg v) (T.deg u + T.deg v) 1)) z).trans (LinearMap.map_zero _))
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (LinearMap.map_smul ..).trans ((congrArg _ ((s i).ψ_letter l (m i))).trans (LinearMap.map_smul ..).symm)

theorem Sited.lies (A : T.Sited L 𝒪 a k) {e : T.Letter M a} (o : e.IsOdd L) (i) : Lies T.reserved (A.G e i) := lies_of_const (K := Up Y.C) T.off_free fun c off => by
  obtain ⟨s, free, val⟩ := exists_const (T := T) off
  have k := G_const A.1 off (fun v x => val ▸ (free a).lim v x) o i
  rwa [← mat_G A.1, ← sec_eq, sec_const A (free a) val, smul_mulVec, A.fix] at k

namespace IsLine
variable (h : T.IsLine L)
include h

omit [Serves Y.C F] in
theorem dim_add (p : 0 ≤ u + v) : Model.dim M (T.deg u + T.deg v) = area (u + v) := by rw [← map_add, h.dim p]

theorem exists_seeds {G : _ → α → Up F} (c : (T.letters L (T.deg u)).IsCoords S.toTwin G) (m : δ ∈ Set.Ioc 0 1) (p : 0 < ε) :
    ∃ (r : ℕ) (s : Fin r → T.Seed M), (∀ j, (s j).δ = δ) ∧ 1 - ε ≤ Mx.rk (mx G fun j => (s j).letter l) := by
  obtain ⟨r, e, plain, small⟩ := (h.generates (v := (δ, δ)) m.1 m.1).exists_letters one_pos (half_pos p)
  choose ξ g eq using plain
  obtain rfl := funext eq
  refine ⟨r, fun j => ⟨δ, m, ξ j, g j⟩, fun _ => rfl, not_lt.1 fun lt => ?_⟩
  obtain ⟨n, k, pos⟩ := ((tendsto_natCast_atTop_atTop.eventually (c.large _ lt)).and (eventually_gt_atTop 0)).exists
  specialize small n (mod_cast pos)
  rw [Rat.cast_natCast] at small
  have le := (Prod.mk_le_mk.2 ⟨m.2, m.2⟩).trans l
  have z : (0 : ℝ) < n := mod_cast pos
  have nonneg : (0 : ℝ × ℝ) ≤ (δ, δ) + ((n : ℝ), (n : ℝ)) := by constructor <;> exact (add_pos m.1 z).le
  have inj : Function.Injective (PermutationTwist.map S.γ (((T.isFree_one (T.mono le)).maps M).lim L (n, n))) := by
    have k {a b} (x : T.deg ((δ, δ) + ((n : ℝ), (n : ℝ))) = a) (y : T.deg (u + ((n : ℝ), (n : ℝ))) = b) : Function.Injective (act L a b 1) := by
      subst x y; exact h.injective nonneg (add_le_add le le_rfl)
    exact fun x y e => k (map_add ..) (map_add ..) ((T.lim_one L (T.mono le) _ x).symm.trans (Eq.trans e (T.lim_one L (T.mono le) _ y)))
  replace k := add_le_add small.le <| le_trans ((Rk.map_eq inj ((T.letters L _).image S.toTwin (fun j => T.plain (g j)) (n, n)) ⊥).ge.trans (Rk.mono (by
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    exact ⟨x, m, by rw [Letters.sum_apply, Letters.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => ψ_map L _ _ (m i trivial)⟩) bot_le)) k
  have := (Mx.rk_nonneg _).trans lt.le
  rw [Rk.add_of_le le_top bot_le, Rk_letters, h.dim_add nonneg, Prod.mk_add_mk, area_diag z.le, area_diag (add_pos m.1 z).le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
  nlinarith [m.1, mul_pos p (pow_pos z 2)]

theorem exists_unit (A : T.Sited L 𝒪 (T.deg u) 1) : ∃ y : (Up F)ˣ, Lies T.reserved y.1 ∧ ∀ v, 0 ≤ v → letI W := (graph L (fun s : T.Seed M => A.G (s.letter l) 0) v).map (.snd ..)
    W ≤ (S.upTo v).map (times _ y.1) ∧ .ofReal (area v) ≤ Rk W ⊥ := by
  let W (v) := (graph L (fun s : T.Seed M => A.G (s.letter l) 0) v).map (.snd ..)
  have upper {v} (p : 0 ≤ v) : Rk (W v) ⊥ ≤ .ofReal (area v) := by
    rw [← h.dim p, ← Rk_row S L, Rk.map_bot]
    refine le_trans ?_ (Rk.mono_left (le_top (a := (graph L (fun s : T.Seed M => A.G (s.letter l) 0) v).map (.fst ..))))
    rw [Rk.map_bot]; refine le_trans ?_ (Rk.self_inf _ _).le; exact Rk.anti_right fun p m => graph_zero l A.1 m.1 m.2
  have mem {v x} (s : T.Seed M) (m : x ∈ S.O (v - (s.δ, s.δ))) : A.G (s.letter l) 0 • x ∈ W v := ⟨_, Submodule.subset_span ⟨s, x, m, rfl⟩, rfl⟩
  obtain ⟨δ, -, m, t⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  have : ∀ n, ∃ y : Up F, Lies T.reserved y ∧ 1 - δ n ≤ ‖y‖ ∧ ∀ v, (S.O (v - (δ n, δ n))).map (times _ y) ≤ W v := fun n => by
    obtain ⟨r, s, same, large⟩ := h.exists_seeds l A.coords (Set.Ioo_subset_Ioc_self (m n)) (m n).1
    obtain ⟨w, -, t, const, -, -, -, e⟩ := A.coords.exists_frame (k := 1) (T.isRow L _) 𝒪 (fun j => (s j).letter l) ((Mx.rk_le_rows _).trans (by simp))
    obtain ⟨U, sub, count, on⟩ := (lies_pi.2 fun j => A.lies ((s j).isOdd l) 0).exists_countable
    obtain ⟨g, fix, lies⟩ := Free.exists_into (count.union S.countable) (Nominal.lies ((mx A.G (fun j => (s j).letter l) * w) 0 0)) T.spare
    refine ⟨_, lies.mono (Set.union_subset (Set.inter_subset_left.trans (Set.union_subset sub fun _ m => .inl (.inl m))) Set.subset_union_right), ?_, ?_⟩
    · grw [large, Laurent.rank_smul]; exact (congrArg Mx.rk e).ge.trans ((Mx.rk_mul_le_left ..).trans ((Mx.rk_le_sum _).trans (by simp only [Fin.sum_univ_one]; rfl)))
    rintro v _ ⟨x, m, rfl⟩
    rw [DistribSMul.toLinearMap_apply, mul_apply, Finset.smul_sum, Finset.sum_smul]
    refine sum_mem fun j _ => ?_
    rw [smul_mul', show g • mx A.G (fun j => (s j).letter l) 0 j = A.G ((s j).letter l) 0 from congrFun (on.fixed (fix · <| .inl ·)) j, mul_smul]
    exact mem _ (by simpa only [zero_add, same] using ((const j 0).copy (fix · <| .inr ·)).poly.mem m)
  choose y lies large le using this
  have lower (v n) : .ofReal ((1 - δ n) * area (v - (δ n, δ n))) ≤ Rk ((S.O (v - (δ n, δ n))).map (times Y.C (y n))) ⊥ := by
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((large n).trans (Mx.rk_unit (.of fun _ _ => y n)).ge) (area_nonneg _))) ((S.le_Rk_image ..).trans ?_)
    exact le_trans (Rk.mono (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, ⟨_, m () trivial, rfl⟩, funext fun _ => by simp [lin_apply]⟩) (Submodule.map_bot _).le) (Rk.map_le (LinearMap.pi fun _ : Unit => .id) ..)
  have lim (v) : Tendsto (fun n => (1 - δ n) * area (v - (δ n, δ n))) atTop (𝓝 (area v)) :=
    (Continuous.tendsto' (f := fun δ => (1 - δ) * area (v - (δ, δ))) (by unfold area; fun_prop) 0 _ (by simp [Prod.mk_zero_zero])).comp t
  choose B count sub dense using fun v : ℚ≥0 × ℚ≥0 => exists_dense (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper (v := (v.1, v.2)) ⟨v.1.cast_nonneg, v.2.cast_nonneg⟩))
  choose R on eq using fun n => exists_rep (J := T.spare) Set.subset_union_right (lies n)
  obtain ⟨ℓ, same, unit, inside⟩ := Eventually.exists (f := slow) <| (along_eq (.of_forall eq)).and <| (eventually_countable_forall.2 fun n =>
    slow_le (r := δ n) (fun l => (tendsto_mk₃ (rep (y l))).const_sub 1) ((t.eventually_le_const (m n).1).mono fun l k => by rw [mk_rep]; linarith [large l])).and <|
    eventually_countable_forall.2 fun v => (eventually_countable_ball (count v)).2 fun x k => S.eventually_along (x := x) (v := (v.1, v.2)) (y := y) fun ε p =>
      ((lim (v.1, v.2)).eventually_const_lt (sub_lt_self _ p)).mono fun n lt => (Rk.mono ((Submodule.span_singleton_le_iff_mem ..).2 (sub v k))
        (Submodule.map_mono ((S.O_mono (sub_le_self _ (Prod.mk_le_mk.2 ⟨(m n).1.le, (m n).1.le⟩))).trans (S.O_le _)))).trans_lt <|
          (Pads.Rk_sub (le n _) (upper ⟨v.1.cast_nonneg, v.2.cast_nonneg⟩) (mul_nonneg (sub_nonneg.2 (m n).2.le) (area_nonneg _)) (lower _ n)).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff p).2 (sub_lt_comm.1 lt))
  replace unit : IsUnit (along ℓ y) := isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (sub_nonpos.1 (ge_of_tendsto' t fun n => unit n _ ((tendsto_mk₃ _).const_sub 1))))
  obtain ⟨z, e⟩ := unit
  have back (v) : (S.upTo v).map (times Y.C z.1) = (S.upTo v).comap (times _ z⁻¹.1) := le_antisymm
    (by rintro _ ⟨x, m, rfl⟩; rwa [Submodule.mem_comap, DistribSMul.toLinearMap_apply, DistribSMul.toLinearMap_apply, ← mul_smul, z.inv_mul, one_smul]) fun x m => ⟨_, m, smul_inv_smul z x⟩
  simp only [← e, back] at inside
  refine ⟨z, e ▸ same ▸ lies_mk₃ fun q => (on _).apply q, fun v p => ⟨?_, le_of_tendsto' (ENNReal.tendsto_ofReal (lim v)) fun n => (lower v n).trans (Rk.mono_left (le n v))⟩⟩
  rw [back]
  refine (Submodule.map_span_le ..).2 ?_
  rintro _ ⟨s, x, m, rfl⟩
  refine Pads.mem_upTo fun η pos => ?_
  obtain ⟨⟨i, a⟩, j, b⟩ := And.intro (exists_rat_btwn (lt_add_of_pos_right v.1 pos)) (exists_rat_btwn (lt_add_of_pos_right v.2 pos))
  lift i to ℚ≥0 using (Rat.cast_nonneg (K := ℝ)).1 (p.1.trans a.1.le)
  lift j to ℚ≥0 using (Rat.cast_nonneg (K := ℝ)).1 (p.2.trans b.1.le)
  rw [Rat.cast_nnratCast] at a b
  exact S.upTo_mono (a := (i, j)) ⟨a.2.le, b.2.le⟩ ((S.saturated _).comap (times Y.C z⁻¹.1) (bot_unique ((Rk.anti_right (Submodule.span_le.2 (inside (i, j)))).trans (dense (i, j)).le))
    (mem s (S.O_mono (sub_le_sub_right (show v ≤ (↑i, ↑j) from ⟨a.1.le, b.1.le⟩) _) m)))

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.IsLine
