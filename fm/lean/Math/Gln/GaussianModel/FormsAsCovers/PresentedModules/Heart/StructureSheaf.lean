import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.SectionSequences
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.Variety

noncomputable section
namespace FormsAsCovers.Language
open Filter Topology Function Grand Grand.Variety FormsAsCovers.Tests FormsAsCovers.Tests.Tower
open QuaternionForms (Rk)
open scoped ENNReal

variable {K P ι : Type} [GaussianFoundations.Laurent.OpField K] {d : ℕ} {T : Tower K d P} {D U V : P → ℝ}

theorem vol_le_add : U ∈ T.space.Convex → V ∈ T.space.Convex → T.vol U ≤ T.vol (U + V) := fun ⟨Q, u⟩ ⟨L, v⟩ =>
  le_of_tendsto_of_tendsto' (T.tendsto u) (T.tendsto (T.add u v)) fun n => by
    obtain ⟨φ, -, l⟩ := (T.polytope v n).exists_vertex 0
    refine le_of_eq_of_le ?_ (vol_mono _ (D := Q n + fun G => G φ) (add_le_add le_rfl l))
    rw [vol_eq _ (T.polytope u n), vol_eq _ ((T.polytope u n).add (isPolytope_unit φ)), Chow.of_add (T.polytope u n).toric (isToric_unit φ)]; simp

theorem vol_nsmul (k : ℕ) : U ∈ T.space.Convex → T.vol (k • U) = k ^ d * T.vol U := fun ⟨_, u⟩ =>
  tendsto_nhds_unique (T.tendsto (near_nsmul u k)) <| ((T.tendsto u).const_mul _).congr fun n => by
    simpa only [Rat.cast_natCast, Nat.cast_smul_eq_nsmul, Pi.smul_apply] using ((T.X n).vol_smul (T.polytope u n) k.cast_nonneg).symm

theorem vol_le_pow {k : ℕ} (u : U ∈ T.space.Convex) (v : V ∈ T.space.Convex) (h : k • V - U ∈ T.space.Convex) : T.vol U ≤ k ^ d * T.vol V :=
  (vol_le_add u h).trans_eq (by rw [add_sub_cancel, vol_nsmul k v])

theorem eventually_nsmul {Y : Space P} {c : ℝ} (v : V ∈ Y.Convex) (h : c • V - D ∈ Y.Convex) : ∀ᶠ k : ℕ in atTop, k • V - D ∈ Y.Convex :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun n l => by convert add_mem h (Y.Convex.smul_mem (sub_nonneg.2 l) v) using 1; module

theorem eventually_under {Y : Space P} {H : Y.Convex} (g : Y.under H) : ∀ᶠ k : ℕ in atTop, k • H.1 - g ∈ Y.Convex :=
  g.2.elim fun _ h => eventually_nsmul H.2 h.2

theorem exists_volume (𝒰 : Ultrafilter ι) {U V : ι → P → ℝ} {k : ℕ} (u : ∀ i, U i ∈ T.space.Convex) (v : ∀ i, V i ∈ T.space.Convex)
    (h : ∀ i, k • V i - U i ∈ T.space.Convex) : ∃ x, Tendsto (fun i => T.vol (U i) / T.vol (V i)) 𝒰 (𝓝 x) :=
  have pos {U} (u : U ∈ T.space.Convex) : 0 ≤ T.vol U := u.elim fun _ => vol_nonneg
  ((isCompact_Icc (a := (0 : ℝ)) (b := k ^ d)).ultrafilter_le_nhds' (𝒰.map fun i => T.vol (U i) / T.vol (V i)) (univ_mem' (f := (𝒰 : Filter ι)) fun i =>
    ⟨div_nonneg (pos (u i)) (pos (v i)), div_le_of_le_mul₀ (pos (v i)) (by positivity) (vol_le_pow (u i) (v i) (h i))⟩)).imp fun _ => And.right

variable [Algebra ℚ K]

theorem length_whole (D) : length T.wholeMod Rk D = Rk (T.Γ id D) ⊥ :=
  congrArg (Rk (T.Γ id D)) (eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun v _ => zero_smul T.Ring v))

theorem length_eq : U ∈ T.space.Convex → (length T.wholeMod Rk U).toReal = T.vol U := fun ⟨_, u⟩ => by
  rw [length_whole, Γ_eq u, Rk_limΓ u, ENNReal.toReal_ofReal (vol_nonneg u)]

theorem length_ne_top (v : V ∈ T.space.Convex) (h : V - D ∈ T.space.Convex) : length T.wholeMod Rk D ≠ ∞ := by
  rw [length_whole]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T.vol V)) (Rk.le_of_fg fun A m g => ?_)
  obtain rfl | ⟨U, Q, u, l, m⟩ := exists_of_fg g m
  · simp
  obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (T.space.Convex.add_mem ⟨Q, u⟩ h) v
  grw [Rk.mono_left m, Rk_limΓ u, vol_le_add ⟨Q, u⟩ h, ← Rk_limΓ a, ← Rk_limΓ b]
  exact Rk.mono_left (limΓ_le a b fun p => by have : U p ≤ D p := l p; dsimp; linarith)

theorem HasSheaf.congr {G B S : Type} [AddCommGroup G] [DecidableEq G] [_root_.Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    {𝔸 : RamanujanBound.Axes 𝒜 d} {N f f'} (h : HasSheaf 𝔸 N f) (e : ∀ g ∈ N, f g = f' g) : HasSheaf 𝔸 N f' :=
  let ⟨R, a, b, c, M, h⟩ := h; ⟨R, a, b, c, M, fun g m => e g m ▸ h g m⟩

theorem hasSheaf_tower (H : T.space.Convex) : HasSheaf (T.whole.axes H) {g | g.1 ∈ T.space.Convex} fun g => T.vol g :=
  (hasSheaf T.wholeMod Rk H fun g => (eventually_under g).exists.elim fun k => length_ne_top (nsmul_mem H.2 k)).congr fun _ => length_eq

variable (T ι) in
abbrev large := Filtration.family fun _ : ι => T.whole

theorem hasSheaf_large (H : (T.space.family ι).Convex) (𝒰 : Ultrafilter ι) : ∃ f, HasSheaf ((large ι T).axes H) {g | g.1 ∈ (T.space.family ι).Convex} f ∧
    ∀ g, g.1 ∈ (T.space.family ι).Convex → Tendsto (fun i => T.vol (curry g.1 i) / T.vol (curry H.1 i)) 𝒰 (𝓝 (f g)) := by
  choose! f lim using fun (g : Space.under H) (m : g.1 ∈ (T.space.family ι).Convex) => exists_volume 𝒰 m H.2 (eventually_under g).exists.choose_spec
  refine ⟨f, .limit (fun i => hasSheaf_term T.wholeMod Rk H i fun g => (eventually_under g).exists.elim fun k h => length_ne_top (nsmul_mem (H.2 i) k) (h i))
    (fun _ m n => (T.space.family ι).Convex.add_mem m (nsmul_mem H.2 n)) (w := fun i => (T.vol (curry H.1 i))⁻¹)
    (fun i => inv_nonneg.2 (vol_nonneg (H.2 i).choose_spec)) fun g m => (lim g m).congr fun i => by rw [length_eq (m i), inv_mul_eq_div], lim⟩

theorem hasSheaf_generic (H Z : T.space.Convex) (𝒰 : Ultrafilter ℕ) : ∃ f, HasSheaf (T.whole.axes H) {g | g.1 ∈ T.space.Convex} f ∧
    ∀ g, g.1 ∈ T.space.Convex → Tendsto (fun N : ℕ => T.vol (g.1 + N • Z.1) / T.vol (H.1 + N • Z.1)) 𝒰 (𝓝 (f g)) := by
  have up {U} (u : U ∈ T.space.Convex) (N : ℕ) := add_mem u (nsmul_mem Z.2 N)
  have dom (g : Space.under H) : ∃ k : ℕ, ∀ N : ℕ, k • (H.1 + N • Z.1) - (g.1 + N • Z.1) ∈ T.space.Convex :=
    let ⟨k, h⟩ := ((tendsto_add_atTop_nat 1).eventually (eventually_under g)).exists
    ⟨k + 1, fun N => by convert up h (k * N) using 1; module⟩
  choose k dom using dom
  choose! f lim using fun (g : Space.under H) (m : g.1 ∈ T.space.Convex) => exists_volume 𝒰 (up m) (up H.2) (dom g)
  refine ⟨f, .limit (fun N => hasSheaf_add T.wholeMod Rk H (nsmul_mem Z.2 N) fun g => length_ne_top (nsmul_mem (up H.2 N) _) (dom g N))
    (fun _ m n => T.space.Convex.add_mem m (nsmul_mem H.2 n)) (w := fun N : ℕ => (T.vol (H.1 + N • Z.1))⁻¹)
    (fun N => inv_nonneg.2 (vol_nonneg (up H.2 N).choose_spec)) fun g m => (lim g m).congr fun N => by rw [length_eq (up m N), inv_mul_eq_div], lim⟩

end FormsAsCovers.Language
