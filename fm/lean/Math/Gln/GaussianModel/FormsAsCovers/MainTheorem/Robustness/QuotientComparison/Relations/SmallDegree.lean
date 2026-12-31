import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.LatticeQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Fractions.LeftFraction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostRegularity

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Ram Finset
open GaussianFoundations.Laurent hiding reach
open Products.Rough (ex dm HasLengths)
open Covers (Cvx)
open Robustness.Exact (off)
open Link (kos gauge_le differential)

variable {P K : Type} [Divisors P] [OpField K] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {a b c h u v p : Deg H}
  {s t : Y.Ring} {η ω : ℝ}

variable (M a b s) in
noncomputable abbrev hit : M.obj a →ₗ[Kᵐᵒᵖ] M.obj b := (M.act a b (Y.all.of (b - a) s)).hom

theorem sectionAction_sectionAction (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(c - b)) (x) : hit M b c t (hit M a b s x) = hit M a c (t * s) x := congr($(Tests.Filtration.act_of M m n) x)

theorem sectionAction_sum {ι : Type} [Fintype ι] {s : ι → Y.Ring} (m : ∀ i, s i ∈ Y.all.sec ↑(b - a)) (x) : hit M a b (∑ i, s i) x = ∑ i, hit M a b (s i) x := by
  rw [hit, Tests.Filtration.of_sum fun i _ => m i]; exact map_sum (AddMonoidHom.mk' (M.act a b · x) fun _ _ => by rw [map_add]; rfl) ..

theorem sectionAction_comm (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec ↑(b - a)) (n : s ∈ Y.all.sec ↑(c - a)) (e : u + a = b + c) (x) : hit M c u z (hit M a c s x) = hit M b u s (hit M a b z x) := by
  rw [sectionAction_sectionAction n (sub_eq_sub_iff_add_eq_add.2 e ▸ m), sectionAction_sectionAction m (sub_eq_sub_iff_add_eq_add.2 (e.trans (add_comm b c)) ▸ n), Subring.mem_center_iff.1 z.2]

variable (M a h) in
noncomputable def socle : Submodule Kᵐᵒᵖ (M.obj a) := ⨅ s : Y.all.sec h, (hit M a (a + h) s).ker

theorem rank_ker_le_mul_add_rank_socle (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec v) (cv : Cvx u) (small : Cvx (h - (d + 1) • u)) :
    Rk (hit M a (a + v) z).ker ⊥ ≤ (d + 1) * Rk (hit M (a + u) (a + u + v) z).ker ⊥ + Rk (socle M a h) ⊥ := by
  obtain ⟨y, chart, mem, -⟩ := Y.all.params cv
  replace mem i := Summit.Model.Over.mem_step (Y := Y) (u := u) (mem i) a
  refine (Rk.triangle _ (socle M a h) _).trans (add_le_add ((gauge_le Rk (.pi fun i => hit M a (a + u) (y i)) fun x (k : _ = _) => ⟨fun i _ => ?_, fun k => ?_⟩ :
    _ ≤ Rk (.pi .univ fun _ => (hit M (a + u) (a + u + v) z).ker) (.pi .univ fun _ => ⊥)).trans_eq (by rw [Rk.pi]; simp)) le_rfl)
  · exact (sectionAction_comm z (Summit.Model.Over.mem_step m a) (mem i) (by abel) x).trans ((congrArg _ k).trans (map_zero _))
  refine (Submodule.mem_iInf _).2 fun ⟨s, n⟩ => ?_
  obtain ⟨t, l, rfl⟩ := (Products.Spans.divides_of_isChart _ chart).2 small s (Y.sec_le (le_of_eq (by push_cast; module)) n)
  replace l i : t i ∈ Y.all.sec ↑(a + h - (a + u)) := Y.sec_le (le_of_eq (by push_cast; module)) (l i)
  simp only [LinearMap.mem_ker, ← Subring.mem_center_iff.1 (y _).2]
  rw [sectionAction_sum fun i => Y.all.mul_mem_sub (mem i) (l i)]
  exact sum_eq_zero fun i _ => (sectionAction_sectionAction (mem i) (l i) x).symm.trans ((congrArg _ (k i trivial)).trans (map_zero _))

variable (M) in
def IsSlim : Prop := ∀ ⦃a : Deg H⦄, Cvx a → (Rk (A := K)).IsFinite (M.obj a)

theorem IsSlim.onto {W} (fin : IsSlim M) (g : M ⟶ W) (s : ∀ a, Function.Surjective (g.app a).hom) : IsSlim W := fun a c => ⟨ne_top_of_le_ne_top (fin c).1 <| by
  rw [← LinearMap.range_eq_top.2 (s a), ← Submodule.map_top, Rk.map_left]; exact Rk.anti_right bot_le⟩

theorem ker_le_socle (fin : IsSlim M) (ca : Cvx a) (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec v) (cv : Cvx v) {n : ℕ} (pos : 0 < n) (small : Cvx (h - ((d + 1) * n) • v))
    (onto : ∀ j < n, ex ⊤ (hit M (a + j • v) (a + j • v + v) z).range ≤ ω) :
    dm (hit M a (a + v) z).ker ≤ (d + 1) * (dm (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) / n + ω) + dm (socle M a h) := by
  let L (b) := dm (⊤ : Submodule Kᵐᵒᵖ (M.obj b))
  obtain ⟨j, i, le⟩ := exists_le_of_sum_le (nonempty_range_iff.2 pos.ne') (f := fun j => L (a + j • v) - L (a + (j + 1) • v)) (g := fun _ => L a / n) (by
    rw [sum_range_sub' (fun j => L (a + j • v)), sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), zero_smul, add_zero]; exact sub_le_self _ (Products.Rough.ex_nonneg ..))
  rw [mem_range] at i
  have cj : Cvx (a + j • v) := (ca.add (cv.smul j.cast_nonneg)).congr
  obtain ⟨_, _, _⟩ := And.intro (fin ca) (And.intro (fin cj) (fin (cj.add cv)))
  have := rank_ker_le_mul_add_rank_socle (M := M) (a := a) (h := h) (u := j • v) z m (cv.smul j.cast_nonneg).congr (small.add ((cv.smul (sub_nonneg.2 (Nat.cast_le.2 i.le))).smul (d + 1).cast_nonneg)).congr
  replace this := ENNReal.toReal_mono (by finiteness [Rk.ne_top (socle M a h) ⊥, Rk.ne_top (hit M (a + j • v) (a + j • v + v) z).ker ⊥]) this |>.trans ENNReal.toReal_add_le
  rw [ENNReal.toReal_mul, ← Nat.cast_succ, ENNReal.toReal_natCast, Nat.cast_succ] at this
  refine this.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  have rank := Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M (a + j • v) (a + j • v + v) z) ⊤
  replace onto := onto j i
  rw [Submodule.map_top, top_inf_eq] at rank; rw [Products.Rough.ex_of_le le_top] at onto; rw [succ_nsmul, ← add_assoc] at le
  change dm _ ≤ _; linarith only [rank, onto, le]

theorem IsNearIsoToQuotients.push {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {U : Submodule Kᵐᵒᵖ V} {N η δ} {N' : Bool → Submodule Kᵐᵒᵖ W} (h : IsNearIsoToQuotients ⊤ U N η)
    (f : V →ₗ[Kᵐᵒᵖ] W) (onto : Rk ⊤ f.range ≤ δ) (le : ∀ j, N j ≤ (N' j).comap f) (ker : ∀ j, Rk ((N' j).comap f) (N j) ≤ δ) : IsNearIsoToQuotients ⊤ (U.map f) N' (δ + η) := fun j => by
  simp only [IsNearIsoToQuotients, Transport.Frame.gauge_eq, inf_top_eq] at h ⊢
  refine ⟨(Rk.triangle ..).trans (add_le_add onto ?_), fun i => ?_⟩
  · rw [← Submodule.map_top, Rk.map_left]
    exact (Rk.anti_right (sup_le (Submodule.map_le_iff_le_comap.1 le_sup_left) ((le j).trans (Submodule.comap_mono le_sup_right)))).trans (h j).1
  rw [Submodule.map_inf_eq_map_inf_comap, Rk.map_left]
  exact (Rk.triangle _ (U ⊓ N j) _).trans (add_le_add ((Rk.inf_inf ..).trans (add_le_of_nonpos_of_le (Rk.self _).le (ker j))) ((Rk.anti_right (le i)).trans ((h j).2 i)))

theorem IsNearIsoToQuotients.full {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] {U I Z : Submodule Kᵐᵒᵖ V} {N η δ} (h : IsNearIsoToQuotients ⊤ U N η) (gen : Rk ⊤ (I ⊔ Z) ≤ δ) (le : Z ≤ U) (j) (ker : Z ≤ N j) :
    Rk ⊤ (U ⊓ I ⊔ N j) ≤ η + δ := by
  simp only [IsNearIsoToQuotients, Transport.Frame.gauge_eq, inf_top_eq] at h
  rw [← sup_eq_right.2 ker, ← sup_assoc, inf_sup_assoc_of_le _ le]
  exact (Rk.triangle ..).trans (add_le_add (h j).1 ((Rk.sup_sup ..).trans (add_le_of_le_of_nonpos ((Rk.self_inf ..).trans_le ((Rk.mono_left le_top).trans gen)) (Rk.self _).le)))

theorem kos_times {x : Fin k → Subring.center Y.Ring} {y z : Subring.center Y.Ring} (mem : ∀ i, (x i).1 ∈ Y.all.sec u) (m : y.1 ∈ Y.all.sec ↑(b - a)) (n : z.1 ∈ Y.all.sec ↑(v - u)) :
    kos Rk M (fun i => Y.all.cen v (x i * z)) v b ≤ ∑ U : Finset (Fin k), off Rk (hit M (a + #U • u) (b + #U • v) (z ^ #U * y).1) + kos Rk M (Y.all.cen u <| x ·) u a := by
  have pow (j : ℕ) : (z ^ j * y).1 ∈ Y.all.sec ↑(b + j • v - (a + j • u)) := by
    induction j with
    | zero => simpa using m
    | succ j ih => rw [pow_succ', mul_assoc]; exact Y.sec_le (le_of_eq (by push_cast; module)) (Y.all.mul n ih)
  refine (Link.homology_near Rk (D := differential M (Y.all.cen u <| x ·) u a) (.piMap fun U => hit M (a + #U • u) (b + #U • v) (z ^ #U * y).1) fun w => funext fun U => ?_).trans ?_
  swap; · rw [← add_assoc, add_comm (Rk ⊤ _)]; exact add_le_add (Link.off_pi Rk _) le_rfl
  refine (congrArg (hit M (a + #U • u) (b + #U • v) (z ^ #U * y).1) (Products.Whole.diff_apply (M := M) ..)).trans
    ((map_sum ..).trans (.trans (sum_congr rfl fun i o => (map_zsmul ..).trans (congrArg _ ?_)) (Products.Whole.diff_apply (M := M) ..).symm))
  have step (a u : Deg H) : a + #U • u - (a + #(U.erase i) • u) = u := by rw [← card_erase_add_one o]; module
  have p := sectionAction_sectionAction (M := M) ((step a u).symm ▸ mem i) (pow #U) (w (U.erase i))
  have q := sectionAction_sectionAction (M := M) (t := (x i * z).1) (c := b + #U • v) (pow #(U.erase i)) (by rw [step]; simpa using Y.all.mul (mem i) n) (w (U.erase i))
  simp only [hit, step] at p q
  refine p.trans (.trans (congrArg (hit M _ _ · _) ?_) q.symm)
  exact congrArg Subtype.val (show z ^ #U * y * x i = x i * z * (z ^ #(U.erase i) * y) by rw [← card_erase_add_one o]; ring)

theorem exists_kos_tiny (k r : ℕ) : ∃ n : ℕ, ∀ {P K : Type} [Divisors P] [OpField K] {d} {X : Summit.Model P d} {Y : X.Over} {H} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {a b u v : Deg H}
    {x : Fin k → Subring.center Y.Ring} {y z : Subring.center Y.Ring} {w : Fin (r + 1) → _} {η}, (∀ i, (x i).1 ∈ Y.all.sec u) → y.1 ∈ Y.all.sec ↑(b - a) →
    Products.Lat.Divides Y w ↑(u + v) (r • (u + v).1) → (∀ i ≤ n, kos Rk M (Y.all.cen u <| x ·) u (a + i • u) ≤ η ∧ ∀ j ≤ n, letI c := b + j • v + i • u
      off Rk (hit M (a + i • u) c (z ^ j * y).1) ≤ η ∧ off Rk (hit M c (c + v) z) ≤ η) → z.1 ∈ Y.all.sec v → kos Rk M (Y.all.cen (u + v) <| w ·) (u + v) b ≤ n * η := by
  obtain ⟨n, eq⟩ : ∃ n, (r + 1 + (r + 1) + 1) * (k + 1 + (r + 1) + 1) = n := ⟨_, rfl⟩
  obtain ⟨C, large, costly⟩ := exists_ge_ge (n + k) (2 ^ n * (2 ^ k + 1))
  refine ⟨C, fun {P K} _ _ d X Y H M a b u v x y z w η mem first div good step => ?_⟩
  have of (g : Deg H) s := Tests.Filtration.of_mem (F := Y.all) g s
  refine (Link.kos_product Rk (y := (Y.all.cen u <| x ·)) (w := ![Y.all.cen v z]) (g := u) (g' := v) (η := (2 ^ k + 1) * η)
    (Ω := fun l => {c | ∃ i j : ℕ, i + l ≤ n ∧ j + l ≤ n ∧ b + j • v + i • u = c}) (fun _ => of ..) (Fin.forall_fin_one.2 (of ..)) (fun _ => of ..)
    (fun _ => Fin.forall_fin_one.2 (Summit.Prime.StrongRankDescent.pow_mem_span div (SetLike.mul_mem_graded (of u _) (of v _))))
    ⟨fun _ _ _ _ ⟨i, j, _, _, e⟩ => ⟨i, j, by omega, by omega, e⟩, ?_⟩ ?_ (by exact eq) _ ⟨0, 0, by simp⟩).trans (by grw [← mul_assoc, ← costly]; simp)
  · rintro _ (e | e | e) l _ ⟨i, j, _, _, rfl⟩ <;> rw [show _ = _ from e]
    exacts [⟨i + 1, j, by omega, by omega, by module⟩, ⟨i, j + 1, by omega, by omega, by module⟩, ⟨i + 1, j + 1, by omega, by omega, by module⟩]
  rintro _ ⟨i, j, _, _, rfl⟩
  have pow (j : ℕ) : (z ^ j * y).1 ∈ Y.all.sec ↑(b + j • v + i • u - (a + i • u)) := by
    induction j with
    | zero => simpa using first
    | succ j ih => rw [pow_succ', mul_assoc]; exact Y.sec_le (le_of_eq (by push_cast; module)) (Y.all.mul step ih)
  constructor
  · have := kos_times (M := M) (z := 1) (v := u) mem (pow j) (Y.all.one_mem_sub u)
    simp only [mul_one, one_pow, one_mul] at this
    refine this.trans ((add_le_add (sum_le_card_nsmul _ _ η fun U _ => ?_) (good i (by omega)).1).trans_eq (by simp [add_one_mul]))
    have := ((good (i + #U) (by have := card_finset_fin_le U; omega)).2 j (by omega)).1
    rwa [add_smul, ← add_assoc, ← add_assoc] at this
  have := ((good i (by omega)).2 j (by omega)).2
  rw [hit, add_sub_cancel_left] at this
  exact (Link.kos_single Rk (of ..)).trans (le_mul_of_one_le_of_le le_add_self this)

variable (M p) in
def IsStout (R : ℝ) (ω : ℝ → ℝ) : Prop := ∀ θ ∈ Set.Ioc 0 1, ∀ ⦃a b : Deg H⦄ ⦃s⦄, Cvx (a - p) → Cvx (R • p - b) → Cvx (b - a) → Cvx (θ • p - (b - a)) → s ∈ Y.all.sec ↑(b - a) → 1 - θ ≤ ‖Y.fn s‖ →
  off Rk (hit M a b s) ≤ .ofReal (ω θ)

variable (X) {ω : ℝ → ℝ} {R ε : ℝ} (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (R0 : 0 ≤ R) (z : 0 < ε)
include lim R0 z

omit [OpField K] in
theorem eventually_rank_range_sectionAction_le : ∀ᶠ ζ in 𝓝 0, ∀ θ₀ ≤ ζ, ∀ {K : Type} [OpField K] {Y : X.Over} {H} {p a b : Deg H} {t} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}, X.IsBig H →
    Transport.IsAmple (Y.all.rich H) p → IsStout M p R (ω <| max · θ₀) → Cvx (a - p - p) → Cvx (R • p - a) → Cvx (R • p - b) → t ∈ Y.all.sec ↑(b - a) → ‖Y.fn t‖ ≤ ζ → Rk (hit M a b t).range ⊥ ≤ .ofReal ε := by
  obtain ⟨θ, small, m⟩ := ((lim.eventually_le_const z).and (Ioc_mem_nhdsGT one_pos)).exists
  have θ0 := m.1
  filter_upwards [eventually_le_nhds (show 0 < θ ^ d * θ / (R + θ) ^ d by positivity), eventually_le_nhds θ0] with ζ le less θ₀ low K _ Y H p a b t M big am h x x' y i rank
  have c : Cvx p := am.nef
  have pos := Covers.vol_pos big am
  obtain ⟨w, j, unit⟩ := Y.exists_central (((x.add c).add c).add y)
  have mem : w.1 * t ∈ Y.all.sec ↑(R • p) := by convert Y.all.mul j i using 2; simp; module
  obtain ⟨τ, mτ, _, -, large, e⟩ := Summit.Free.exists_fraction (s := w.1 * t) (g := 0) (c.smul θ0.le) (c.smul θ0.le) (Covers.vol_pos big (am.smul θ0)) θ0.le (by
    grw [map_zero, Submodule.map_zero, Summit.Free.Rk_map_le (c.smul R0) (c.smul θ0.le) mem, ← Submodule.coe_add, ← add_smul, Submodule.coe_smul, Submodule.coe_smul, X.vol_smul c (by positivity),
      X.vol_smul c θ0.le, map_mul, rank_mul_le_right, rank, le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp)))
  rw [zero_mul, mul_assoc, unit.mul_right_eq_zero] at e
  rw [← sub_sub_cancel a (θ • p)] at mτ
  have onto := le_add_self.trans (h θ m (x.add (c.smul (sub_nonneg.2 m.2))).congr x' (c.smul θ0.le).congr Cvx.zero.congr mτ large)
  rw [← Submodule.map_top, Rk.map_left]
  refine (Rk.anti_right ?_).trans (onto.trans (ENNReal.ofReal_le_ofReal ((congrArg ω (max_eq_left (low.trans less))).trans_le small)))
  rintro _ ⟨v, rfl⟩; exact (sectionAction_sectionAction mτ i v).trans (by rw [e]; simpa using sectionAction_sum (M := M) (b := b) (s := Empty.elim) nofun v)

end FormsAsCovers.Summit.Robustness.Compare
