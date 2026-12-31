import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.InteriorDefects
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.DeepComplexRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MatchedPairSubmodules

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Ranks

open CategoryTheory RamanujanBound Finset Transport Transport.Frame FormsAsCovers.Shear

theorem exists_interior (r : ℕ) [NeZero r] : ∃ o : ℕ, 1 ≤ o ∧ ∀ K : ℕ, ∃ (N : ℕ) (C : ℝ), ∀ (i : Frame.Case r) {h c} {Q : i.𝔸.Mod i.c.R} {η}, IsAmple i.A h → (∀ n ∈ Icc 1 N, irreg Q (n • h) ≤ η) →
    c - o • h ∈ i.A.nef → K • h - c ∈ i.A.nef → irreg Q c ≤ C * η := by
  obtain ⟨o, one, C₁, p₁, first⟩ := exists_range r 1
  refine ⟨o, by omega, fun K => ?_⟩
  obtain ⟨N, -, C₂, p₂, second⟩ := exists_range r (K + 1)
  refine ⟨o + N, cost r K * (C₂ * C₂ + C₁ * C₁), fun i h c Q η am reg low high => ?_⟩
  obtain ⟨⟨σ, k⟩, τ, l⟩ := And.intro (first i am) (second i am)
  have dom : Dom i.A ((K : ℝ) • h) c := by
    rw [Nat.cast_smul_eq_nsmul]; exact ⟨by convert add_mem low (nsmul_mem am.nef (K + o)) using 1; module, high⟩
  have part J (X : i.𝔸.Mod i.c.R) : side J X c ≤ cost r K * size h X := side_le_row.trans (Transport.row_le am.nef dom X)
  have both {n} (m : n ∈ Icc 1 (o + N)) := (irreg_eq Q _).ge.trans (reg n m)
  have := cost_twist_constant_pos r K
  grw [irreg_eq, side_ext (τ.isExt (-(1 / 10)) Q) (.Iio 0), side_ext (σ.isExt (1 / 10) Q) (.Ioi 0),
    side_eq_zero (J := .Iio 0) (l.clean (τ.above_hi (-(1 / 10)) Q).mono (nef_trans (nef_sub am.nef K.le_succ) high)), side_eq_zero (J := .Ioi 0) fun _ => k.no_pos (σ.below_lo (1 / 10) Q).mono low,
    part (.Iio 0), part (.Ioi 0), l.le_mass (τ.lo _ Q), k.le_mass (σ.hi _ Q),
    l.lo_le fun n m => (le_add_of_nonneg_right side_nonneg).trans (both (Icc_subset_Icc le_add_self le_add_self m)),
    k.hi_le fun n m => (le_add_of_nonneg_left side_nonneg).trans (both (Icc_subset_Icc_right le_self_add m))]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Robustness.Ranks

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Finset Summit.Prime
open Robustness.Link (kos gauge_le)
open Robustness.Covers (Cvx)
open Robustness.Exact (off)
open Transport.Frame (rowModuleFunctor rowsOf)

variable {P K : Type} [Grand.Limit.Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b : Deg H} {η δ : ENNReal}
  {M W Q : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem Mimics.trans (k : Mimics a b η W M) (l : Mimics a b δ M Q) {ε} (le : η + δ ≤ ε) : Mimics a b ε W Q := fun s m => by
  grw [(l s m).1, (k s m).1, (k s m).2, (l s m).2, ← le]; exact ⟨le_of_eq (by ring), le_of_eq (by ring)⟩

theorem mimics_of_square {f : W.obj a →ₗ[Kᵐᵒᵖ] Q.obj a} {g : W.obj b →ₗ[Kᵐᵒᵖ] Q.obj b} (comm : ∀ s v, g (hit W a b s v) = hit Q a b s (f v)) (p : off Rk f ≤ η) (q : off Rk g ≤ η) :
    Mimics a b (η + η) W Q ∧ Mimics a b (η + η) Q W := by
  have key {α β : Type} [Fintype α] [Fintype β] (s : α → β → Y.Ring) : letI e := (Fintype.card α + Fintype.card β) * (η + η); letI u := table a b W s; letI v := table a b Q s
      (Rk v.range ⊥ ≤ Rk u.range ⊥ + e ∧ Rk u.ker ⊥ ≤ Rk v.ker ⊥ + e) ∧ Rk u.range ⊥ ≤ Rk v.range ⊥ + e ∧ Rk v.ker ⊥ ≤ Rk u.ker ⊥ + e := by
    have eq v : LinearMap.piMap (fun _ : β => g) (table a b W s v) = table a b Q s (LinearMap.piMap (fun _ : α => f) v) := funext fun j => by simp [table_apply, comm]
    have x : off Rk (.piMap fun _ : α => f) ≤ (Fintype.card α + Fintype.card β) * η := (Link.off_pi Rk _).trans (by grw [p]; simp [add_mul])
    have y : off Rk (.piMap fun _ : β => g) ≤ (Fintype.card α + Fintype.card β) * η := (Link.off_pi Rk _).trans (by grw [q]; simp [add_mul])
    rw [mul_add]
    generalize (Fintype.card α + Fintype.card β) * η = e, LinearMap.piMap (fun _ : α => f) = F, LinearMap.piMap (fun _ : β => g) = G, table a b W s = u, table a b Q s = v at eq x y
    have down {V V' : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] (f : V →ₗ[Kᵐᵒᵖ] V') (U) : Rk (.map f U) ⊥ ≤ Rk U ⊥ := (Rk.map_left ..).trans_le (Rk.anti_right bot_le)
    refine ⟨⟨(Rk.triangle _ (F.range.map v) _).trans ((add_comm ..).trans_le (add_le_add ((Rk.mono_left ?_).trans (down G _))
      (le_add_right (((Rk.mono_left (Submodule.map_top v).ge).trans (Rk.map_le ..)).trans (le_add_self.trans x))))),
      (rk_le_range F _).trans (add_le_add (Rk.mono_left ?_) (le_add_right (le_self_add.trans x)))⟩, (rk_le_range G _).trans (add_le_add (Rk.mono_left ?_) (le_add_right (le_self_add.trans y))), ?_⟩
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨_, ⟨w, rfl⟩, eq w⟩
    · rintro _ ⟨w, (z : _ = _), rfl⟩; exact (eq w).symm.trans (by rw [z, map_zero])
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨_, (eq w).symm⟩
    have : Rk (v.ker.comap F) u.ker ≤ Rk G.ker ⊥ := gauge_le Rk u fun w m => ⟨(eq w).trans m, id⟩
    grw [Rk.triangle v.ker (F.range ⊓ v.ker), Rk.inf_self, Rk.mono_left (le_top (a := v.ker)), le_add_self.trans x, ← Submodule.map_comap_eq, down, Rk.triangle (v.ker.comap F) u.ker, this,
      le_self_add.trans y]
    exact le_of_eq (by ring)
  exact ⟨fun s _ => (key s).1, fun s _ => (key s).2⟩

theorem IsGuided.trans {h k} (g : IsGuided M h k δ) (l : ∀ i ≤ 2 * k + 3, ∀ j ≤ 2 * k + 3, Mimics (i • h) (j • h) η W M) : IsGuided W h k (η + δ) :=
  g.imp fun _ => .imp_right fun g => ⟨fun _ _ _ p q r s t => le_add_left (g.1 p q r s t), fun i p j q => Mimics.trans (l i p j q) (g.2 i p j q) le_rfl⟩

theorem table_twist {α β : Type} [Fintype α] {g} (s : α → β → _) : table a b (M.twist g) s = table (a + g) (b + g) M s := by simp only [table, hit, add_sub_add_right_eq_sub]

theorem twist_comm {g : Deg H} (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec g) (s v) : hit M b (b + g) z (hit M a b s v) = hit (M.twist g) a b s (hit M a (a + g) z v) := by
  obtain ⟨t, k, e⟩ := Tests.Filtration.exists_of (Tests.Filtration.of_mem (F := Y.all) (b - a) s)
  simpa only [hit, add_sub_add_right_eq_sub, e] using sectionAction_comm (u := b + g) z (Summit.Model.Over.mem_step m a) k (by abel) v

theorem Mimics.twist {g a' b' : Deg H} (k : Mimics a' b' η W Q) (p : a + g = a') (q : b + g = b') : Mimics a b η (W.twist g) (Q.twist g) := fun s m => by
  subst p q
  have e (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) : table a b (M.twist g) s = table (a + g) (b + g) M s := by simp only [table, hit, add_sub_add_right_eq_sub]
  rw [e, e]; exact k s (by rwa [add_sub_add_right_eq_sub])

theorem off_error {A B : ModuleCat.{0} Kᵐᵒᵖ} {f : A ⟶ B} {η} (p : elen A ≠ ⊤) (q : elen B ≠ ⊤) (l : Generic.error f ≤ η) : off Rk f.hom ≤ .ofReal η := by
  have : (Rk (A := K)).IsFinite A := ⟨p⟩; have : (Rk (A := K)).IsFinite B := ⟨q⟩
  have sum := Products.Rough.dim_map_eq_sub_dim_inf_ker f.hom ⊤
  rw [Submodule.map_top, top_inf_eq] at sum; rw [Generic.error, Transport.Seeds.erank_eq_Rk] at l
  change Products.Rough.dm (⊤ : Submodule Kᵐᵒᵖ A) + Products.Rough.dm (⊤ : Submodule Kᵐᵒᵖ B) - 2 * Products.Rough.dm _ ≤ _ at l
  rw [← ENNReal.ofReal_toReal (a := off Rk f.hom) (ENNReal.add_ne_top.2 ⟨Rk.ne_top _ _, Rk.ne_top _ _⟩)]
  exact ENNReal.ofReal_le_ofReal (ENNReal.toReal_add_le.trans (show Products.Rough.dm _ + Products.Rough.ex _ _ ≤ _ by linarith only [l, sum, Products.Rough.ex_of_le (le_top (a := f.hom.range))]))

theorem same_of_divides {u : Deg H} {x : Fin (d + 1) → _} (am : Transport.IsAmple (Y.all.rich H) u) (div : Products.Lat.Divides Y x u (d • u.1)) : Transport.Same (Y.all.axes H) (Values.axesOf am x) :=
  Transport.IsAmple.same (𝔸' := Values.axesOf am x) am fun j => Summit.Model.pow_mem_trans am.axes.central ((Y.all.axes H).central j)
    ((inferInstance : Transport.Same (Y.all.axes H) am.axes).1 j) fun i => ⟨_, StrongRankDescent.pow_mem_span div (am.axes.mem i)⟩

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_guided [NeZero d] (k : ℕ) : ∀ᶠ t : ℕ in Filter.atTop, ∃ N C : ℕ, 1 ≤ t ∧
    ∀ {P K : Type} [Grand.Limit.Divisors P] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {X : Summit.Model P d} {Y : X.Over} {H} {h : Deg H}
    {V : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {κ M n η} {Q : (Y.all.axes H).Mod Kᵐᵒᵖ}, Transport.IsAmple (Y.all.rich H) h → 0 ≤ η → N ≤ n →
    Generic.Casts V ((rowModuleFunctor _ _).obj M) κ h n η → Generic.IsNear κ h n M Q η → IsGuided (V.twist (t • h)) h k (C * .ofReal η) := by
  obtain ⟨o₀, one, inner⟩ := Ranks.exists_interior d
  refine (Filter.eventually_ge_atTop (o₀ + d * (k + 1))).mono fun t late => ?_
  obtain ⟨o, more, eq⟩ : ∃ o ≥ o₀, o + d * (k + 1) = t := ⟨t - d * (k + 1), by omega⟩
  obtain ⟨N, c, inner⟩ := inner (t + 2 * k + 3 + (d + 2) * (k + 1))
  obtain ⟨D, large, six⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 ^ (d + 1) * (d + 2) * c)).and (Filter.eventually_ge_atTop 6)).exists
  refine ⟨N + (t + 2 * k + 3), D, by omega, fun {P K _ _ _ X Y H h V κ M n η Q} am η0 le casts near => ?_⟩
  have ch : Cvx h := am.nef
  obtain ⟨⟨g, small⟩, Z, u, v, roof⟩ := And.intro casts.near near.roof
  have mimic {i j} (p : i ∈ Icc 1 (N + (t + 2 * k + 3))) (q : j ∈ Icc 1 (N + (t + 2 * k + 3))) : Mimics (i • h) (j • h) (D * .ofReal η) V (rowsOf Q) := by
    have p' := Icc_subset_Icc_right le p; have q' := Icc_subset_Icc_right le q
    have hom {A B : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (f : A ⟶ B) := mimics_of_square (η := .ofReal η) (a := i • h) (b := j • h) fun _ => map_sectionAction f
    have spaces {A B : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ)} (f : A ⟶ B) {a} (l : isoError (f.app a) ≤ η) : off Rk (((rowModuleFunctor _ _).map f).app a).hom ≤ .ofReal η :=
      (StrongRankDescent.off_map_app_eq_isoError ..).trans_le (ENNReal.ofReal_le_ofReal l)
    have cast {j} (m : j ∈ Icc 1 n) : off Rk (g.app (Generic.rung m)).hom ≤ .ofReal η := off_error (casts.finite (Generic.rung m).2) (Generic.hasRows_rowModule _ _) (small j m)
    intro α β _ _ s m
    exact (Mimics.trans (ε := D * .ofReal η) (Mimics.trans
      (mimics_of_square (fun _ w => congr($(g.comm (Generic.rung p') (Generic.rung q') (Tests.Filtration.of_mem ..)) w)) (cast p') (cast q')).1
      (hom _ (spaces u (roof i p').2.1) (spaces u (roof j q').2.1)).2 le_rfl) (hom _ (spaces v (roof i p').2.2) (spaces v (roof j q').2.2)).1 (by grw [← six]; exact le_of_eq (by push_cast; ring))) s m
  refine ⟨(rowsOf Q).twist (t • h), fun a => (inferInstance : Products.Rough.HasLengths (rowsOf Q)) (a + t • h), fun a u x low high au short div => ?_,
    fun i p j q => Mimics.twist (mimic (i := i + t) (j := j + t) (mem_Icc.2 (by omega)) (mem_Icc.2 (by omega))) (add_smul ..).symm (add_smul ..).symm⟩
  have := same_of_divides au div
  subst eq
  refine (StrongRankDescent.kos_eq (Values.axesOf (F := Y.all) au x) a).trans_le ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' η0]
  refine ENNReal.ofReal_le_ofReal ((Products.Rough.submoduleKoszulLength_twist (M := rowsOf Q) (Z := ⊤)).trans_le <|
    (Products.Rough.koszulDefect_top_rowModule.trans_le (Ranks.defect_coh_le_of_irreg_le (η := c * η) fun j l => inner ⟨Y.all.rich H, ⟨Kᵐᵒᵖ⟩⟩ am
    (fun i m => near.irreg i (Icc_subset_Icc_right (by omega) m)) 
    (show Cvx (a + (o + d * (k + 1)) • h + j • u - o₀ • h) from ((low.add (ch.smul (sub_nonneg.2 (Nat.cast_le.2 more)))).add
      ((Cvx.of (Weak.isConvex_of_ample au)).smul j.cast_nonneg)).congr)
    (show Cvx ((o + d * (k + 1) + 2 * k + 3 + (d + 2) * (k + 1)) • h - (a + (o + d * (k + 1)) • h + j • u)) from
      ((high.add (short.smul (d + 2).cast_nonneg)).add ((Cvx.of (Weak.isConvex_of_ample au)).smul (sub_nonneg.2 (Nat.cast_le.2 l.le)))).congr))).trans (by grw [← large, ← mul_assoc]))

end FormsAsCovers.Summit.Robustness.Compare
