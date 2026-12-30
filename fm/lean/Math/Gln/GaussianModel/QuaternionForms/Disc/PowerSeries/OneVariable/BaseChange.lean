import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.SquarePart
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Frames

noncomputable section
namespace QuaternionForms.DiscSeries
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite
open scoped PowerSeries Matrix MvPowerSeries.WithPiTopology

variable {E κ σ B Z W M : Type} [VField E] [Fintype κ] [Ring B] [Ring Z] [Ring W]

theorem along_eq [AddCommGroup M] [Module Bᵐᵒᵖ M] (G : Gauge Bᵐᵒᵖ) {C : B →+* Z} (j : Z →+ M) (h : ∀ f a, j (f * C a) = op a • j f) {I J : RIdeal Z}
    {Y Y' : Submodule Bᵐᵒᵖ M} (o : ∀ y, y ∈ Y ↔ ∃ f ∈ I, j f = y) (k : ∀ f, f ∈ J ↔ j f ∈ Y') : G.along C I J = G Y Y' := by
  let _ : Module Bᵐᵒᵖ Z := .compHom Z C.op
  let i : Z →ₛₗ[C.op] Z := ⟨.id Z, fun _ _ => rfl⟩
  let l : Z →ₗ[Bᵐᵒᵖ] M := ⟨j, fun a f => h f a.unop⟩
  rw [Gauge.along, G.comap_apply i (X := I.comap i) (fun _ m => Submodule.mem_sup_left m) fun y m => ⟨y, m, by simp [i]⟩,
    show J.comap i = Y'.comap l from SetLike.ext k, ← G.map_left]
  congr 1; exact (SetLike.ext o).symm

theorem along_vector (G : Gauge Bᵐᵒᵖ) (C : B →+* Z) {I : RIdeal Z} {z} (m : z ∈ I) (J) : G ⊤ (RIdeal.pull C (RIdeal.colon J z)) ≤ G.along C I J := by
  let _ : Module Bᵐᵒᵖ Z := .compHom Z C.op
  let i : Z →ₛₗ[C.op] Z := ⟨.id Z, fun _ _ => rfl⟩
  let l : B →ₗ[Bᵐᵒᵖ] Z := ⟨⟨(z * C ·), by simp [mul_add]⟩, fun a b => show z * C (b * a.unop) = z * C b * C a.unop by simp [mul_assoc]⟩
  rw [along_eq G (.id Z) (fun _ _ => rfl) (Y := I.comap i) (Y' := Submodule.comap i J) (by simp [i]) fun _ => .rfl]
  exact (G.map_left l ⊤ (Submodule.comap i J)).ge.trans (G.mono_left (Submodule.map_le_iff_le_comap.2 fun _ _ => RIdeal.mul_mem m _))

section
open PowerSeries (X C coeff)

section
variable [TopologicalSpace W] {K : RIdeal W⟦X⟧} {p : κ → W} {b : κ → W⟦X⟧} {h : IsBasisMod C K p b}

def Small (h : IsBasisMod C K p b) : Prop :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃n : α → ℕ⦄, Tendsto n l atTop → ∀ (f : α → W⟦X⟧) m, Tendsto (fun i => h.rem (X ^ n i * f i) m) l (𝓝 0)

variable [IsTopologicalRing W]

theorem Small.tendsto (s : Small h) (f m) : Tendsto (fun n => ∑ i ∈ .range n, h.rem (X ^ i) m * coeff i f) atTop (𝓝 (h.rem f m)) := by
  simpa [X_pow_tail] using (s tendsto_id (Series.tail · f) m).const_sub (h.rem f m)

theorem Small.continuous (s : Small h) (m) : Continuous (h.rem · m) := by
  refine continuous_of_tendsto_nhds_zero ((Pi.evalAddMonoidHom _ m).comp h.rem) fun U u => ?_
  obtain ⟨V, o, a⟩ := exists_nhds_zero_half u
  obtain ⟨n, k⟩ := (eventually_comap.1 ((s (tendsto_comap (f := Prod.fst)) Prod.snd m).eventually_mem o)).exists
  have c : Continuous fun f : W⟦X⟧ => ∑ i ∈ .range n, h.rem (X ^ i) m * coeff i f :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (MvPowerSeries.WithPiTopology.continuous_coeff W _)
  refine mem_map.2 (((c.tendsto' 0 0 (by simp)).eventually_mem o).mono fun f l => ?_)
  simpa [X_pow_tail] using a _ l _ (k (n, Series.tail n f) rfl)

end

variable {K : RIdeal (𝒪 E)⟦X⟧} {p : κ → 𝒪 E} {b : κ → (𝒪 E)⟦X⟧} {f : (𝒪 E)⟦X⟧}

theorem small [VComplete E] (h : IsBasisMod C K p b) : Small h := fun _ _ _ => tendsto_rem h

variable [VComplete E] [UniformSpace W] [IsUniformAddGroup W] [IsTopologicalRing W] [CompleteSpace W] [T2Space W] [Bounded W]
  (h : Division f p b) (φ : 𝒪 E →+* W) (c : Continuous φ)
include h c

omit [IsUniformAddGroup W] [CompleteSpace W] [T2Space W] in
theorem tendsto_mulVec {α : Type} {l : Filter α} {n : α → ℕ} (t : Tendsto n l atTop) (r : α → κ → W) (m) :
    Tendsto (fun i => ((h.matrix (X ^ n i)).map φ *ᵥ r i) m) l (𝓝 0) := by
  simpa [Matrix.mulVec, dotProduct, h.matrix_apply] using tendsto_finsetSum .univ fun j _ =>
    Bounded.mul ((c.tendsto' 0 0 (map_zero φ)).comp (tendsto_rem h.toIsBasisMod t (fun _ => b j) m)) (r · j)

theorem division_map : Division (PowerSeries.map φ f) (fun m => φ (p m)) fun m => PowerSeries.map φ (b m) := by
  refine h.map φ (contracts_of_tendsto (T := Series.mulVecHom ((h.matrix X).map φ)) (continuous_const.matrix_mulVec continuous_id) fun U u => ?_)
  obtain ⟨n, k⟩ := (eventually_comap.1 ((tendsto_pi_nhds.2 (tendsto_mulVec h φ c (tendsto_comap (f := Prod.fst)) Prod.snd)).eventually_mem u)).exists
  exact ⟨n + 1, fun r => by rw [Series.coe_mulVecHom, h.iterate_eq]; exact k (n, _) rfl⟩

theorem rem_map (g m) : (division_map h φ c).rem (PowerSeries.map φ g) m = φ (h.rem g m) :=
  h.rem_map _ φ (PowerSeries.map φ) (by simp) (fun _ m => mem_img.2 (map_dvd _ (mem_img.1 m))) (fun _ => rfl) (fun _ => rfl) ..

theorem small_map : Small (division_map h φ c).toIsBasisMod := fun _ _ n t g m => (tendsto_mulVec h φ c t ((division_map h φ c).rem <| g ·) m).congr fun i => by
  rw [IsBasisMod.rem_stab _ (pow_mem Series.X_mem_stab _)]; congr 1
  exact Matrix.ext fun _ _ => by simp [IsBasisMod.matrix_apply, ← rem_map h φ c]

end

open MvPowerSeries MvPowerSeries.WithPiTopology

instance [TopologicalSpace W] [IsTopologicalRing W] [Bounded W] : Bounded (MvPowerSeries σ W) := ⟨fun h b => by
  classical
  rw [tendsto_iff_coeff_tendsto] at *
  exact fun m => by simpa [coeff_mul] using tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal m) fun x _ => Bounded.mul (h x.1) fun i => coeff x.2 (b i)⟩

def IsStronglyClosed (J : RIdeal (MvPowerSeries σ (𝒪 E))) : Prop := ∀ z (c : ℕ → 𝒪 E) (u : ℕ → MvPowerSeries σ (𝒪 E)),
  (∀ n, len (c n : E) ≤ 1) → (∀ n, u n ∈ J) → Tendsto (fun n => z * C (c n) - u n) atTop (𝓝 0) → z ∈ J

theorem eq_zero_of_tendsto {z : 𝒪 E} {c : ℕ → 𝒪 E} (l : ∀ n, len (c n : E) ≤ 1) (t : Tendsto (z * c ·) atTop (𝓝 0)) : z = 0 := by
  refine 𝒪.ext (eq_zero_of_rks fun s => (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_).antisymm (rks_nonneg ..))
  refine sub_nonpos.1 (ge_of_tendsto' (𝒪.tendsto_iff.1 t (s + ε⁻¹)) fun n => ?_)
  have := (inv_mul_le_iff₀ p).1 ((mul_le_lenTo ε⁻¹ _).trans (ENNReal.ofReal_le_one.1 ((lenTo_le_len ..).trans (l n))))
  simp only [𝒪.coe_mul, 𝒪.coe_zero, sub_zero]
  linarith [rks_sylvester s ε⁻¹ (z : E) (c n)]

theorem firm_bot_mvPowerSeries : IsStronglyClosed (⊥ : RIdeal (MvPowerSeries σ (𝒪 E))) := fun z c u l m t => (Submodule.mem_bot _).2 <| ext fun n =>
  eq_zero_of_tendsto l (by simpa [(Submodule.mem_bot _).1 (m _)] using (tendsto_iff_coeff_tendsto ..).1 t n)

theorem firm_of_isBasisMod [VComplete E] {K : RIdeal (𝒪 E)⟦X⟧} {p : κ → 𝒪 E} {b} (h : IsBasisMod PowerSeries.C K p b) : IsStronglyClosed K := fun z c u l m t =>
  h.rem_eq_zero.1 <| funext fun i => eq_zero_of_tendsto l <| by
    simpa [comp_def, h.rem_eq_zero.2 (m _), show ∀ a, h.rem (z * C a) i = _ from (h.rem_mul z · i)] using (((small h).continuous i).tendsto 0).comp t

variable {J : RIdeal (MvPowerSeries σ (𝒪 E))}

theorem IsStronglyClosed.isClosed [Countable σ] (h : IsStronglyClosed J) : IsClosed (J : Set (MvPowerSeries σ (𝒪 E))) :=
  have : FirstCountableTopology (MvPowerSeries σ (𝒪 E)) := inferInstanceAs (FirstCountableTopology (_ → _))
  IsSeqClosed.isClosed fun u z m t => h z 1 u (by simp) m (by simpa using t.const_sub z)

theorem IsStronglyClosed.levelClosed (h : IsStronglyClosed J) : LevelClosed J := fun I l z m => by
  have (n : ℕ) := ((along_vector Len C m _).trans_eq (l n n)).trans_lt one_pos
  simp only [Len_top, iInf_lt_iff, RIdeal.mem_pull, RIdeal.mem_colon, sup_assoc, Submodule.mem_sup (p := J)] at this
  choose c k b using this
  choose u m w k e using k
  refine h z c u (fun n => (b n).le) m ((tendsto_iff_coeff_tendsto ..).2 fun d => 𝒪.tendsto_iff.2 (tendstoM_of_v fun s => ?_))
  filter_upwards [eventually_gt_atTop d.degree, tendsto_natCast_atTop_atTop.eventually_ge_atTop s] with n p q
  obtain ⟨x, o, y, r, f⟩ := Submodule.mem_sup.1 (k n)
  have : coeff d y = 0 := Submodule.iSup_induction _ (motive := (coeff d · = 0)) r
    (fun i y r => X_pow_dvd_iff.1 (mem_img.1 r) d ((Finsupp.le_degree i d).trans_lt p)) rfl (by simp +contextual)
  simpa [← e, ← f, this] using le_v_of_le (o d) q

end QuaternionForms.DiscSeries
