import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SaturatedBoxRanks

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound NearSectionPair
open FormsAsCovers.Summit.Products (xs relLength_map_left relLength_mono₂)

variable {F Ω P ι : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι] {S : Exchange Y.C F}
  {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : F →ₒ Ω} {W : Plane S φ T.reserved} {o a : Deg H} {b : ι → Deg H} {u v w θ : ℝ × ℝ} {r : ℝ} {z : Up F} {N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)}

theorem Grows.real {f} (h : Grows f r) (mono : ∀ ⦃v w⦄, 0 ≤ v → v ≤ w → f v ≤ f w) (u) : Tendsto (fun v => f (v + u) / area v) atTop (𝓝 r) := by
  have shift := tendsto_atTop_add_const_right _ u tendsto_id
  have k {g : ℝ → ℕ} (t : Tendsto g atTop atTop) (e : Tendsto (fun x => g x / x) atTop (𝓝 1)) : Tendsto (fun v => f (whole (g (v + u).1, g (v + u).2)) / area v) atTop (𝓝 r) := by
    have s := t.prodMap t
    have x := (e.comp tendsto_fst).mul (e.comp tendsto_snd)
    simp only [prod_atTop_atTop_eq] at s x
    replace x := (((Tendsto.comp h s).mul x).comp shift).mul (tendsto_ratio (-u))
    simp only [_root_.mul_one] at x
    refine x.congr' ((shift.eventually ((s.eventually_ge_atTop 1).and (eventually_ge_atTop 1))).mono fun v ⟨k, l⟩ => ?_)
    simp only [Function.comp, id, sub_neg_eq_add] at k l ⊢; generalize v + u = w at k l
    have := one_pos.trans_le l.1; have := one_pos.trans_le l.2; have : 0 < g w.1 := k.1; have : 0 < g w.2 := k.2
    rw [area_of (zero_le_one.trans l)]; simp only [Prod.map]; field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (k tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop) (k tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop)
    ((shift.eventually_ge_atTop 0).mono fun _ p => div_le_div_of_nonneg_right (mono (whole_nonneg _) ⟨Nat.floor_le p.1, Nat.floor_le p.2⟩) (by unfold area; positivity))
    ((shift.eventually_ge_atTop 0).mono fun _ p => div_le_div_of_nonneg_right (mono p ⟨Nat.le_ceil _, Nat.le_ceil _⟩) (by unfold area; positivity))

namespace NearSectionPair

theorem Ample.add (h : T.Ample L a) (p : 0 ≤ w) : T.Ample L (a + T.deg w) := ⟨fun q => by rw [add_assoc, ← map_add]; exact h.generates (add_nonneg p q),
  fun k z l => by rw [add_assoc a, ← map_add]; exact h.onto k z (le_add_of_nonneg_of_le p l)⟩

theorem Above.add (h : T.Above o a) (p : 0 ≤ w) : T.Above o (a + T.deg w) := Eventually.mono h fun _ k => by rw [add_sub_right_comm, add_sub_right_comm]; exact k.add (T.isConvex p)

variable (T N b) in
abbrev family : T.Rays L b := fun v => .pi .univ fun i => N (b i + T.deg v)

variable (T N a) in
structure HasGenericLength : Prop where
  ample : T.Ample L a
  kept ⦃g : Deg H⦄ ⦃x : Subring.center Y.Ring⦄ : x.1 ∈ Y.all.sec g → Preserves N g (Y.steady x)
  one {u : ℝ × ℝ} : 0 ≤ u → Preserves N (T.deg u) 1
  rate {w : ℝ × ℝ} : 0 ≤ w → ∃ σ, Tendsto (fun n : ℕ => xs ⊤ (N (a + T.deg w + T.deg (n, n))) / n ^ 2) atTop (𝓝 σ)

theorem preserves_bot {g : Deg H} {z} (m : z ∈ Y.wideSec g) : Preserves (L := L) ⊥ g z := ⟨m, fun _ _ _ => bot_le⟩

theorem Ample.hasGenericLength_of_ample [Serves Y.C F] (h : T.Ample L a) (𝒪 : Order Y.C F) : T.HasGenericLength (L := L) a ⊥ := ⟨h, fun _ _ m => preserves_bot (steady_mem m), fun p => preserves_bot (Y.wide.one (T.nonneg p)),
  fun p => let ⟨_, ⟨B⟩⟩ := h.exists_sited 𝒪 p; ⟨_, ((h.generates p).tendsto_dim B.1).congr fun _ => congrArg (· / _) (tendsto_nhds_unique tendsto_const_nhds (L.tendsto_dim _))⟩⟩

namespace HasGenericLength
variable [Serves Y.C F] (pencils : W.HasPencils) (clears : T.Clears) (𝒪 : Order Y.C F)
include pencils

omit [Serves Y.C F] in
theorem null (h : T.HasGenericLength a N) (p : 0 ≤ w) : Tendsto (fun n : ℕ => (mass (T.generic N (a + T.deg w + T.deg (n, n))) - mass (N (a + T.deg w + T.deg (n, n)))) / n ^ 2) atTop (𝓝 0) :=
  (tendsto_generic h.kept (pencils.doubling (h.ample.add p)) (h.rate p).choose_spec).congr fun _ => congrArg (· / _) (mass_sub (le_generic h.kept _)).symm

include clears 𝒪

theorem comap_eq (h : T.HasGenericLength a N) (t : ∀ w ≥ 0, Tendsto (fun n : ℕ => mass (N (a + T.deg w + T.deg (n, n))) / n ^ 2) atTop (𝓝 r)) (θ0 : 0 ≤ θ) (poly : S.IsPoly θ z) (on : Lies T.reserved z)
    (unit : IsUnit z) (keeps : Preserves N (T.deg θ) (up T.ι z)) (p : 0 ≤ v) (e : v + θ = w) : (T.generic N (a + T.deg w)).comap (Free.act L _ _ (up T.ι z)) = T.generic N (a + T.deg v) := by
  have q := e ▸ add_nonneg p θ0
  have sub : a + T.deg w - (a + T.deg v) = T.deg θ := by simp [← e]
  obtain ⟨_, ⟨B⟩⟩ := h.ample.exists_sited 𝒪 p
  refine (Preserves.comap_le h.kept (pencils.doubling (h.ample.add q)) (h.rate q).choose_spec (sub ▸ keeps) ?_ (t w q) (t v p)).antisymm (keeps.generic.2 sub)
  exact (clears.tendsto_ker (h.ample.generates p) B.1 W θ0 poly on unit).congr fun n => congrArg (fun b => mass (Free.act L _ b _).ker / _) (by rw [← e, map_add]; abel)

theorem tendsto_family (h : ∀ i, T.HasGenericLength (b i) N) (grows : Grows (fun v => mass (.pi .univ fun i => T.generic N (b i + T.deg v))) r) (u) :
    Tendsto (fun v => xs (.pi .univ fun i => T.generic N (b i + T.deg (v + u))) (.pi .univ fun i => T.generic ⊥ (b i + T.deg (v + u))) / area v) atTop (𝓝 r) := by
  classical
  have bot (i) := (h i).ample.hasGenericLength_of_ample 𝒪
  choose l B using fun i => show ∃ l, Nonempty (T.Sited L 𝒪 (b i) l) by simpa using (h i).ample.exists_sited 𝒪 le_rfl
  have null := (pencils.spans (h · |>.ample)).grows_of (N := fun v => .pi .univ fun i => T.generic ⊥ (b i + T.deg v)) (r := 0) (fun i => (h i).ample.self.tendsto_dim (B i).some.1)
    (by rintro v w z m _ ⟨x, k, rfl⟩ i -; rw [on_scalar]; exact ((bot i).kept m).generic.2 (by simp) (k i trivial)) <| by
      have t := tendsto_finsetSum .univ fun i _ => show Tendsto (fun n : ℕ => mass (T.generic (L := L) ⊥ (b i + T.deg (n, n))) / n ^ 2) atTop (𝓝 0) by
        have t := (bot i).null pencils le_rfl
        rw [map_zero, add_zero] at t; simpa [mass] using t
      simpa only [mass_pi, Finset.sum_div, Finset.sum_const_zero] using t
  have le (a) : T.generic ⊥ a ≤ T.generic N a := generic_mono bot_le a
  refine (sub_zero r ▸ (grows.sub null).real (fun v w p l => ?_) u).congr fun _ => congrArg (· / _) (mass_sub (Submodule.pi_mono fun _ _ => le _))
  simp only [mass_pi, ← Finset.sum_sub_distrib, mass_sub (le _)]
  refine Finset.sum_le_sum fun i _ => ?_
  have z := sub_nonneg.2 l
  rw [← (bot i).comap_eq pencils clears 𝒪 (r := 0) (by simp [mass]) z (Pads.IsPoly.one.mono z) (.of_fixed smul_one) isUnit_one (by rw [map_one]; exact (bot i).one z) p (add_sub_cancel v w), map_one]
  exact (relLength_map_left ..).ge.trans (relLength_mono₂ (Submodule.map_le_iff_le_comap.2 (((h i).one z).generic.2 (by simp))) le_rfl)

theorem pure (h : T.HasGenericLength a N) (θ0 : 0 ≤ θ) (poly : S.IsPoly θ z) (on : Lies T.reserved z) (unit : IsUnit z) (keeps : Preserves N (T.deg θ) (up T.ι z)) (p : 0 ≤ v) (e : v + θ = w) :
    (T.generic N (a + T.deg w)).comap (Free.act L _ _ (up T.ι z)) = T.generic N (a + T.deg v) := by
  obtain ⟨⟨σ, x⟩, τ, y⟩ := And.intro (h.rate le_rfl) ((h.ample.hasGenericLength_of_ample 𝒪).rate le_rfl)
  obtain ⟨l, ⟨B⟩⟩ : ∃ l, Nonempty (T.Sited L 𝒪 a l) := by simpa using h.ample.exists_sited 𝒪 le_rfl
  have t := (h.null pencils le_rfl).add (y.sub x)
  rw [map_zero, add_zero] at t
  have k := tendsto_family pencils clears 𝒪 (fun _ : Unit => h) ((pencils.spans fun _ => h.ample).grows_of (fun _ => h.ample.self.tendsto_dim B.1)
    (by rintro v w z m _ ⟨x, k, rfl⟩ i -; rw [on_scalar]; exact (h.kept m).generic.2 (by simp) (k i trivial))
    (t.congr fun n => by rw [mass_pi, Fintype.sum_unique, relLength_eq_mass_sup_sub ⊤ (N _), top_sup_eq]; change _ + (mass _ / _ - _) = _; ring))
  refine h.comap_eq pencils clears 𝒪 (fun w p => (((tendsto_diag (k w) 0).add ((h.ample.hasGenericLength_of_ample 𝒪).null pencils p)).sub (h.null pencils p)).congr fun n => ?_) θ0 poly on unit keeps p e
  rw [xs, ← mass_sub (Submodule.pi_mono fun _ _ => generic_mono bot_le _), mass_pi, mass_pi, sub_zero, add_comm _ w, map_add, ← add_assoc]; simp [mass]; ring

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.HasGenericLength
