import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.SmallDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Filter Topology Set
open GaussianFoundations.Laurent hiding reach
open Grand.Limit (Divisors)
open RamanujanBound (GrMod)
open Covers (Cvx)
open Robustness.Exact (off)
open Robustness.Link (gauge_le)

variable {P K : Type} [Divisors P] [OpField K] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c e h u : Deg H} {ζ : ℝ} {η δ : ENNReal}

section

variable {V V' V₀ A B : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] [AddCommGroup V₀] [Module Kᵐᵒᵖ V₀] [AddCommGroup A] [Module Kᵐᵒᵖ A] [AddCommGroup B] [Module Kᵐᵒᵖ B]

theorem rk_iInf {U : Submodule Kᵐᵒᵖ V} {U'} (x : Fin n → V →ₗ[Kᵐᵒᵖ] V') (l : ∀ i, Rk (U.map (x i)) U' ≤ η) : Rk U (⨅ i, Submodule.comap (x i) U') ≤ n * η := by
  refine (gauge_le Rk (.pi x) fun v m => ⟨fun _ _ => ⟨v, m, rfl⟩, fun k => (Submodule.mem_iInf _).2 (k · trivial)⟩ : _ ≤ Rk (.pi .univ (U.map <| x ·)) (.pi .univ fun _ => U')).trans ?_
  rw [Rk.pi]; exact (Finset.sum_le_sum fun i _ => l i).trans_eq (by simp)

theorem square_le {r : V₀ →ₗ[Kᵐᵒᵖ] V} {r' : V₀ →ₗ[Kᵐᵒᵖ] V'} {e : V₀ →ₗ[Kᵐᵒᵖ] B} {σ : V →ₗ[Kᵐᵒᵖ] A} {σ' : V' →ₗ[Kᵐᵒᵖ] A} {q : V →ₗ[Kᵐᵒᵖ] B} {q' : V' →ₗ[Kᵐᵒᵖ] B} {T U W : Submodule _ _}
    (den : ∀ u, σ (r u) = σ' (r' u)) (num : ∀ u, q (r u) = q' (r' u) + e u) (k : Rk U (T.map σ') ≤ η) (l : Rk (T.map q') W ≤ δ) :
    Rk (U.comap σ) (W.comap q) ≤ η + δ + (Rk ⊤ r.range + Rk σ'.ker ⊥ + Rk e.range ⊥) := by
  have last : Rk (r.range ⊓ (T.map σ').comap σ) (W.comap q) ≤ δ + Rk σ'.ker ⊥ + Rk e.range ⊥ := by
    refine (gauge_le Rk q ?_ : _ ≤ Rk (((T.map σ').comap σ').map q' ⊔ e.range) W).trans ?_
    · rintro _ ⟨⟨u, rfl⟩, m⟩; exact ⟨Submodule.mem_sup.2 ⟨_, ⟨r' u, (congrArg (· ∈ T.map σ') (den u)).mp m, rfl⟩, _, ⟨u, rfl⟩, (num u).symm⟩, id⟩
    grw [Rk.sup_le_add, Submodule.comap_map_eq, Submodule.map_sup, Rk.sup_le_add, l, Rk.map_left]
    exact add_le_add (add_le_add le_rfl (Rk.anti_right bot_le)) (Rk.anti_right bot_le)
  grw [Rk.triangle (U.comap σ) ((T.map σ').comap σ), Rk.comap_le σ, k, Rk.triangle _ (r.range ⊓ (T.map σ').comap σ) (W.comap q), last, Rk.inf_self,
    show Rk _ r.range ≤ Rk ⊤ r.range from Rk.mono_left le_top]
  exact le_of_eq (by ring)

end

variable (X) in
theorem eventually_ore (z : 0 < ζ) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ {Y : X.Over} {H} {p e e' : Deg H} {σ σ'}, X.IsBig H → Transport.IsAmple (Y.all.rich H) p → Cvx e ∧ Cvx (θ • p - e) → Cvx (θ • p - e') →
    σ ∈ Y.all.sec e → σ' ∈ Y.all.sec e' → Cvx e' → 1 - θ ≤ ‖Y.fn σ'‖ → ∃ r ∈ Y.all.sec ↑(ζ • p), ∃ r' ∈ Y.all.sec ↑(ζ • p + e - e'), 1 - ζ ≤ ‖Y.fn r‖ ∧ σ * r = σ' * r' := by
  filter_upwards [Ioc_mem_nhdsGT z, Ioc_mem_nhdsGT one_pos, ((show Continuous fun θ : ℝ => (ζ + θ) ^ d * (1 + θ) - (ζ - θ) ^ d by fun_prop).tendsto' 0 0 (by simp)
    |>.mono_left nhdsWithin_le_nhds).eventually_le_const (show 0 < ζ ^ d * ζ by positivity)] with θ ⟨θ0, le⟩ ⟨_, one⟩ small Y H p e e' σ σ' big am ⟨ce, ne⟩ ne' m m' ce' rank
  have cp : Cvx p := am.nef
  have cR := cp.smul z.le; have low := cp.smul (sub_nonneg.2 le); have pos := Covers.vol_pos big am
  have cD : Cvx (ζ • p + e - e') := ((low.add ce).add ne').congr
  refine Summit.Free.exists_fraction cD cR (Covers.vol_pos big (am.smul z)) z.le ?_
  have a := Covers.vol_le X (cR.add ce) (b := (ζ + θ) • p) ne.congr; have b := Covers.vol_le X low (b := ζ • p + e - e') (ce.add ne').congr
  rw [Submodule.coe_smul, X.vol_smul cp (by linarith)] at a b ⊢
  obtain ⟨w, n, c, few, unit⟩ := Summit.Model.Over.exists_completion ce' m'
  have o : w * Y.const c ∈ Y.all.sec e' := by simpa using Y.all.mul n (Y.const_mem_sec c)
  have sum : e'.1 + (ζ • p + e - e').1 = (ζ • p + e).1 := by push_cast; abel
  have fill := Summit.Free.map_Γ_le (add_mem m' o) (ζ • p + e - e').1
  have rest := Summit.Free.Rk_map_le ce' cD o
  rw [sum] at fill rest
  have gap := Rk.add_of_le fill bot_le
  rw [← Submodule.map_bot (Summit.Free.op Y (σ' + w * Y.const c)), Rk.map_eq ((Module.End.isUnit_iff _).1 (unit.map (Summit.Free.op Y))).1, Submodule.map_bot,
    Summit.Free.Rk_Γ Y cD, Summit.Free.Rk_Γ Y (cR.add ce)] at gap
  have v0 := Link.vol_nonneg X cD; have v1 := Covers.vol_le X cD (b := ζ • p + e) ce'.congr; have v2 := v0.trans v1
  replace gap := (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top gap.le).trans (ENNReal.ofReal_sub _ v0).ge
  refine (Rk.mono_left ((Summit.Free.map_Γ_le m _).trans_eq (congrArg _ (add_comm e.1 (ζ • p).1)))).trans ((Rk.triangle ..).trans ((add_le_add gap (le_trans ?_ rest)).trans ?_))
  · rw [map_add]; exact (Rk.mono (Submodule.map_add_le ..) (sup_bot_eq _).le).trans ((Rk.sup_sup ..).trans_eq (by rw [Rk.self, zero_add]))
  rw [← ENNReal.ofReal_add (sub_nonneg.2 v1) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  grw [show ‖Y.fn (w * Y.const c)‖ ≤ θ by grw [map_mul, rank_mul_le_right, Y.fn_const, (emb Y.C Y.Fn).rank_map]; linarith only [few, rank], a, ← b]
  linarith only [mul_le_mul_of_nonneg_right small pos.le]

def IsSturdy (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (p F R : Deg H) (ω : ℝ → ℝ) : Prop := ∀ θ ∈ Ioc 0 1, ∀ ⦃a b : Deg H⦄ ⦃s⦄, Cvx (a - F - p) → Cvx (R - b) → Cvx (b - a) →
  Cvx (θ • p - (b - a)) → s ∈ Y.all.sec ↑(b - a) → 1 - θ ≤ ‖Y.fn s‖ → Rk ⊤ (hit M a b s).range ≤ .ofReal (ω θ)

def Injects (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (p : Deg H) (θ r : ℝ) (a : Deg H) : Prop := ∀ ⦃b : Deg H⦄ ⦃s⦄, Cvx (b - a) → Cvx (θ • p - (b - a)) →
  s ∈ Y.all.sec ↑(b - a) → 1 - θ ≤ ‖Y.fn s‖ → Rk (hit M a b s).ker ⊥ ≤ .ofReal r

theorem Injects.mono {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {θ r t} (k : Injects M h θ r a) (f : M' ⟶ M) (inj : Function.Injective (f.app a).hom) (le : r ≤ t) : Injects M' h θ t a :=
  fun b s x y m l => (gauge_le Rk (f.app a).hom fun u (z : _ = _) => ⟨congr($(f.comm a b _) u).symm.trans ((congrArg (f.app b).hom z).trans (map_zero _)),
    fun z => inj (z.trans (map_zero _).symm)⟩ : _ ≤ Rk (hit M a b s).ker ⊥).trans ((k x y m l).trans (ENNReal.ofReal_le_ofReal le))

structure IsSharpRatio (p : Deg H) (θ θ₂ : ℝ) (D e : Deg H) (f : Y.Fn) (σ q : Y.Ring) : Prop extends Covers.IsRatio p θ D e f σ q where
  fine : ‖f * Y.fn σ - Y.fn q‖ ≤ θ₂

omit [OpField K] in
variable (X) in
theorem eventually_faint {ω : ℝ → ℝ} {R θ ε : ℝ} (R0 : 0 ≤ R) (m : θ ∈ Ioc 0 1) (small : ω θ ≤ ε) :
    ∀ᶠ ζ in 𝓝 0, ∀ {K : Type} [OpField K] {Y : X.Over} {H} {p F T a b : Deg H} {t} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}, X.IsBig H →
    Transport.IsAmple (Y.all.rich H) p → IsSturdy M p F T ω → Cvx F → Cvx (a - F - p - p) → Cvx (T - a) → Cvx (R • p - b) → t ∈ Y.all.sec ↑(b - a) → ‖Y.fn t‖ ≤ ζ → Rk (hit M a b t).range ⊥ ≤ .ofReal ε := by
  have θ0 := m.1
  filter_upwards [eventually_le_nhds (show 0 < θ ^ d * θ / (R + θ) ^ d by positivity)] with ζ le K _ Y H p F T a b t M big am h cF x x' y i rank
  have c : Cvx p := am.nef
  have pos := Covers.vol_pos big am
  obtain ⟨w, j, unit⟩ := Y.exists_central ((((x.add cF).add c).add c).add y)
  have mem : w.1 * t ∈ Y.all.sec ↑(R • p) := by convert Y.all.mul j i using 2; simp; module
  obtain ⟨τ, mτ, _, -, large, e⟩ := Summit.Free.exists_fraction (s := w.1 * t) (g := 0) (c.smul θ0.le) (c.smul θ0.le) (Covers.vol_pos big (am.smul θ0)) θ0.le (by
    grw [map_zero, Submodule.map_zero, Summit.Free.Rk_map_le (c.smul R0) (c.smul θ0.le) mem, ← Submodule.coe_add, ← add_smul, Submodule.coe_smul, Submodule.coe_smul, X.vol_smul c (by positivity),
      X.vol_smul c θ0.le, map_mul, rank_mul_le_right, rank, le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp)))
  rw [zero_mul, mul_assoc, unit.mul_right_eq_zero] at e
  rw [← sub_sub_cancel a (θ • p)] at mτ
  have onto := (h θ m (x.add (c.smul (sub_nonneg.2 m.2))).congr x' (c.smul θ0.le).congr Cvx.zero.congr mτ large)
  rw [← Submodule.map_top, Rk.map_left]
  refine (Rk.anti_right ?_).trans (onto.trans (ENNReal.ofReal_le_ofReal small))
  rintro _ ⟨v, rfl⟩; exact (sectionAction_sectionAction mτ i v).trans (by rw [e]; simpa using sectionAction_sum (M := M) (b := b) (s := Empty.elim) nofun v)

variable (X) in
def Rights (ω : ℝ → ℝ) (S ε θ θ₂ : ℝ) : Prop := ∀ {K : Type} [OpField K] {Y : X.Over} {H} {p F R a b c : Deg H} {σ q f η δ} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {T U V : Submodule _ _},
  X.IsBig H → Transport.IsAmple (Y.all.rich H) p → IsSturdy M p F R (ω <| max · θ) → Cvx F → Injects M p θ ε c →
  Cvx (a - F - (4 : ℝ) • p) ∧ Cvx (R - a) → Cvx (S • p - b) → IsSharpRatio p θ θ₂ (b - a) (a - c) f σ q →
  Rk U (T.map (hit M c a σ)) ≤ η → Rk (T.map (hit M c b q)) V ≤ δ → RespectsRatios p θ₂ (η + δ + 4 * .ofReal ε) f U V

variable (X) in
theorem eventually_rights {ω : ℝ → ℝ} {ε : ℝ} (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (z : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ S ≥ 0, ∀ᶠ θ₂ in 𝓝[>] 0, Rights X ω S ε θ θ₂ := by
  obtain ⟨ζ, less, i⟩ := ((lim.eventually_le_const z).and (Ioc_mem_nhdsGT one_pos)).exists
  have t := tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Ioi 0) (a := (0 : ℝ)))
  filter_upwards [Ioc_mem_nhdsGT i.1, eventually_ore X i.1, lim.eventually_le_const (half_pos z), Ioc_mem_nhdsGT one_pos] with θ near ore small m S S0
  filter_upwards [Ioc_mem_nhdsGT m.1, (add_zero (0 : ℝ) ▸ t.add t).eventually (eventually_faint X (ω := (ω <| max · θ)) (ε := ε) S0 m (by grw [max_self, small, half_le_self z.le]))]
    with θ₂ fine tiny K _ Y H p F R a b c' σ' q' f η δ M T U V big am stout cF inj x y old first second c σ q new
  obtain ⟨n₁, n₂⟩ := And.intro old.fine new.near
  replace old := old.toIsRatio
  replace new : Covers.IsRatio p θ (b - a) (a - c) f σ q := ⟨new.convex, show Cvx _ from ((Cvx.of new.narrow).add ((Cvx.of am.nef).smul (sub_nonneg.2 fine.2))).congr, new.den, new.num,
    by linarith only [new.rank, fine.2], n₂.trans fine.2⟩
  have cp : Cvx p := am.nef
  obtain ⟨r, mr, r', mr', full, eq⟩ := ore big am ⟨new.convex, new.narrow⟩ old.narrow new.den old.den old.convex old.rank
  replace mr : r ∈ Y.all.sec ↑(c - (c - ζ • p)) := by rwa [sub_sub_cancel]
  replace mr' : r' ∈ Y.all.sec ↑(c' - (c - ζ • p)) := by convert mr' using 3; abel
  have mq := new.num; have mq' := old.num; rw [sub_add_sub_cancel] at mq mq'
  have mem := sub_mem (Y.all.mul_mem_sub mr mq) (Y.all.mul_mem_sub mr' mq')
  have low : Cvx (c - F - (3 : ℝ) • p) := ((x.1.add (.of new.narrow)).add (cp.smul (sub_nonneg.2 m.2))).congr
  have high : Cvx (R - c) := (x.2.add (.of new.convex)).congr
  replace tiny := tiny big am stout cF (low.add (cp.smul (sub_nonneg.2 i.2))).congr (high.add (cp.smul i.1.le)).congr y mem (by
    rw [show Y.fn (q * r - q' * r') = (f * Y.fn σ' - Y.fn q') * Y.fn r' - (f * Y.fn σ - Y.fn q) * Y.fn r by
      simp only [sub_mul, mul_assoc, ← map_mul, eq, map_sub]; abel]
    exact (norm_sub_le ..).trans (add_le_add ((rank_mul_le_left ..).trans n₁) ((rank_mul_le_left ..).trans n₂)))
  have off₁ := (stout ζ i (low.add (cp.smul (x := 2 - ζ) (by linarith only [i.2]))).congr high (cp.smul i.1.le).congr Cvx.zero.congr mr full).trans (ENNReal.ofReal_le_ofReal ((congrArg ω (max_eq_left near.2)).trans_le less))
  refine (square_le (r := hit M (c - ζ • p) c r) (r' := hit M _ c' r') (e := hit M _ b (q * r - q' * r')) (fun u => by rw [sectionAction_sectionAction mr new.den, sectionAction_sectionAction mr' old.den, eq]) (fun u => ?_) first second).trans
    (by grw [off₁, inj old.convex old.narrow old.den old.rank, tiny]; exact (le_self_add (b := ENNReal.ofReal ε)).trans_eq (by ring))
  rw [sectionAction_sectionAction mr mq, sectionAction_sectionAction mr' mq']
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel] using
    sectionAction_sum (M := M) (s := ![q' * r', q * r - q' * r']) (Fin.forall_fin_two.2 ⟨Y.all.mul_mem_sub mr' mq', mem⟩) u

variable {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem IsNearIsoToQuotients.closed {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {U : Submodule Kᵐᵒᵖ V} {U' : Submodule Kᵐᵒᵖ W} {N N'} (h : IsNearIsoToQuotients ⊤ U N η) (k : IsNearIsoToQuotients ⊤ U' N' η)
    (x : Fin n → V →ₗ[Kᵐᵒᵖ] W) (into : ∀ i, Rk (U.map (x i)) U' ≤ η ∧ N true ≤ (N' true).comap (x i)) (ker : Rk (⨅ i, (N' false).comap (x i)) (N false) ≤ η) (both : Rk (N true ⊓ N false) U ≤ η) :
    Rk (⨅ i, U'.comap (x i)) U ≤ (2 * n + 3) * η := by
  simp only [IsNearIsoToQuotients, Transport.Frame.gauge_eq, inf_top_eq] at h k
  have inside : Rk U (⨅ i, U'.comap (x i)) ≤ n * η := rk_iInf x (into · |>.1)
  have single : Rk ((⨅ i, U'.comap (x i)) ⊓ N true) (N false) ≤ n * η + η := (Rk.triangle ..).trans (add_le_add (rk_iInf x fun i =>
    (Rk.mono_left (Submodule.map_le_iff_le_comap.2 (inf_le_inf (iInf_le _ i) (into i).2))).trans ((k true).2 false)) ker)
  generalize ⨅ i, U'.comap (x i) = T at inside single ⊢
  have total : Rk T (U ⊓ T ⊔ N true ⊓ T) ≤ η + n * η := by
    rw [← sup_inf_assoc_of_le _ inf_le_right, Rk.inf_self]
    exact (Rk.triangle ..).trans (add_le_add ((Rk.mono_left le_top).trans (h true).1) ((Rk.sup_sup ..).trans (add_le_of_le_of_nonpos ((Rk.self_inf ..).trans_le inside) (Rk.self _).le)))
  have rest : Rk (N true ⊓ T) U ≤ n * η + η + η := (Rk.triangle ..).trans (add_le_add (le_trans
    (show _ ≤ Rk (T ⊓ N true) (N false) from gauge_le Rk .id fun _ m => ⟨⟨m.2, m.1⟩, And.intro m.1⟩) single) both)
  grw [Rk.triangle T (U ⊓ T ⊔ N true ⊓ T), total, Rk.sup_le_add, rest, Rk.eq_zero inf_le_left]; exact le_of_eq (by ring)

theorem le_socle {y : Fin (d + 1) → Subring.center Y.Ring} (div : Products.Lat.Divides Y y u (d • u.1)) (small : Cvx (h - (d + 1) • u)) (eq : a + u = b) :
    ⨅ i, (hit M a b (y i)).ker ≤ socle M a h := fun x k => (Submodule.mem_iInf _).2 fun ⟨s, n⟩ => by
  subst eq
  have mem i := Summit.Model.Over.mem_step (Y := Y) (u := u) (div.1 i) a
  obtain ⟨t, l, rfl⟩ := div.2 small s (Y.sec_le (le_of_eq (by push_cast; module)) n)
  replace l i : t i ∈ Y.all.sec ↑(a + h - (a + u)) := Y.sec_le (le_of_eq (by push_cast; module)) (l i)
  simp only [LinearMap.mem_ker, ← Subring.mem_center_iff.1 (y _).2]
  rw [sectionAction_sum fun i => Y.all.mul_mem_sub (mem i) (l i)]
  exact Finset.sum_eq_zero fun i _ => (sectionAction_sectionAction (mem i) (l i) x).symm.trans ((congrArg _ ((Submodule.mem_iInf _).1 k i)).trans (map_zero _))

theorem socle_tiny {y : Fin n → Y.Ring} (mem : ∀ i, y i ∈ Y.all.sec h) (pos : 0 ≤ (b - a).1) :
    Rk (socle M b h) ⊥ ≤ Rk ⊤ (hit M a b 1).range + (n * Rk (hit M (a + h) (b + h) 1).ker ⊥ + Rk (⨅ i, (hit M a (a + h) (y i)).ker) ⊥) := by
  refine (Rk.triangle _ ((hit M a b 1).range ⊓ socle M b h) _).trans (add_le_add ((Rk.inf_self ..).trans_le (Rk.mono_left le_top)) ?_)
  rw [← Submodule.map_comap_eq, Rk.map_left]
  refine (Rk.anti_right bot_le).trans ((Rk.triangle ..).trans (add_le_add (rk_iInf (U' := ⊥) (hit M a (a + h) <| y ·) fun i => Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v m => ?_)) le_rfl))
  exact (sectionAction_comm 1 (Y.all.one pos) (Summit.Model.Over.mem_step (mem i) a) (by abel) v).trans ((Submodule.mem_iInf _).1 (Submodule.mem_comap.1 m) ⟨_, mem i⟩)

end FormsAsCovers.Summit.Robustness.Compare
