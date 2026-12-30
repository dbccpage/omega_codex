import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Hodge
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Scalars
namespace FormsAsCovers.Blur.True.HodgeSquare
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Equation
open Grand.Variety (late)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A}
  (S : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

set_option maxHeartbeats 1600000

theorem map_sec {f : S.F →ₒ S.F} {c : ℚ} {p : 0 < c} {h : IsAuto (Op (ground 𝓖).k.lin) f} (above : S.tower.Above (S.tower.map h p))
    (a : ∀ s, f (S.y s) ∈ S.ring) (b : ∀ s, f (S.x s) ∈ S.ring) {D} {s : UltraPower S.F late} (m : s ∈ (S.square mem).sec ((c : ℝ) • D)) :
    UltraPower.map late f s ∈ (S.square mem).sec D := by
  refine ⟨Set.mem_of_eq_of_mem (termwise_const f s).symm (Tower.termwise_mem (fun _ => above) ?_), ?_⟩
  · rw [← map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]; exact m.1
  obtain ⟨s, k, rfl⟩ := S.mem_poly.1 m.2
  exact S.mem_poly.2 ⟨_, fun i => S.map_mem f.toRingHom a b (k i), (UltraPower.map_mk ..).symm⟩

theorem flows_act : HasFlows (S.square mem) := fun k z => by
  have p : (0 : ℚ) < (k : ℚ)⁻¹ := by positivity
  have l := S.lifts_flow ⟨_, p⟩
  rw [show -Real.log ((k : ℚ)⁻¹ : ℚ) = Real.log k by simp] at l
  have e : (S.square mem).root k = S.flow ⟨_, inv_pos.2 p⟩ := (dite_eq_right z).trans (congrArg S.flow (Subtype.ext (inv_inv _).symm))
  refine ⟨S.flow ⟨_, p⟩, l, fun D (f : UltraPower S.F late) m => ⟨S.map_sec mem (S.flow_above ⟨_, p⟩).2 (fun _ => by rw [flow_y]; exact S.y_mem _)
    (fun _ => by rw [flow_x]; exact S.x_mem _) (by rwa [Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 z)]), ?_⟩⟩
  obtain ⟨f, rfl⟩ := UltraPower.mk_surjective late f
  rw [e]
  change UltraPower.map late (S.flow _) (UltraPower.map late (S.flow _) (UltraPower.mk late f)) = UltraPower.mk late f
  simp only [UltraPower.map_mk]
  exact congrArg _ (funext fun i => DFunLike.congr_fun (S.flow_inv ⟨_, p⟩) (f i))

variable {a : ℕ} {φ₀ : Grand.Test (Fin n) ℝ} (z : a ≠ 0) (m₀ : φ₀ ∈ thetas n) (eq : ∀ i, (γ i).1 = mixed a i φ₀)
include eq

theorem isModular : IsModular (S := S.square mem) (Size.mixed z m₀) 𝓖 M.x γ where
  scalar g φ := (M.scalar φ).2 g
  mem_thetas := mem
  tail := by simpa only [eq] using mixed_tail z m₀
  tendsto g := by simpa only [eq] using tendsto_mixed z m₀ g
  theta := rfl
  mem m _ p := (S.square m).Θ_mem p
  unit {ψ} m ne := by
    refine ⟨fun i => Grand.Volume.ofMap (𝓖.u ψ i).rep.1, fun i => Lin.Map.graph_injective (by simp), ?_⟩
    refine Set.mem_of_eq_of_mem (congrArg (UltraPower.mk late) (funext fun i => congrArg (M.x _ * ·) (S.fixed_eq _))) ?_
    exact S.mem_sec₁ mem (M.unit m ne)

theorem isTrue (le : 𝔾 ≤ special n) (halves : Halves (Size.mixed z m₀) (𝔾.subgroupOf (Diagonal.Label n))) (tests : ∀ Φ ∈ criterion n, ∀ ψ ∈ Φ, ψ.val ∈ V)
    (remote : SeesRemote (S := S.square mem) M.x) : IsTrue (S := S.square mem) (Size.mixed z m₀) 𝓖 M.x γ (𝔾.subgroupOf (Diagonal.Label n)) where
  toIsModular := S.isModular mem z m₀ eq
  halves := halves
  criterion := tests
  remote := remote
  stable g m _ := stable ⟨g, m⟩ _
  root {k} ne j side φ := by
    rw [show (S.square mem).root k = S.flow ⟨k, by positivity⟩ from dite_eq_right ne]
    obtain rfl | rfl := List.mem_pair.1 side
    exacts [(S.flow_y ..).trans (congrArg S.y (M.root_x ..)), (S.flow_x ..).trans (congrArg S.x (M.root_x ..))]
  generate t p _ x y := S.fixed_generate (D := (t, t)) ⟨p, p⟩ x y
  closed {D s} m k := ⟨S.tower.mem_𝒜.2 fun t => by
    obtain ⟨D', rfl⟩ : ∃ D', deg D' = t := ⟨(t 0, t 1), by ext j; fin_cases j <;> rfl⟩
    rw [← map_add]; exact S.tower.saturated_Γ _ (k D'), m⟩
  act {g g'} m m' := by
    have maps (g D) {s : UltraPower S.F late} (k : s ∈ (S.square mem).sec D) : UltraPower.map late (S.hom g) s ∈ (S.square mem).sec D :=
      S.map_sec mem (S.acts.above g ⟨⟨.id _, S.acts.const g⟩, (S.hom g⁻¹).toRingHom, .id _, S.acts.const _, fun s =>
        (S.acts.mul ..).symm.trans (by rw [inv_mul_cancel]; exact S.acts.one s)⟩) (fun _ => (congrArg (· ∈ S.ring) (S.hom_y ..)).mpr (S.y_mem _))
        (fun _ => (congrArg (· ∈ S.ring) (S.hom_x ..)).mpr (S.x_mem _)) (by rwa [Rat.cast_one, one_smul])
    have inv (g : 𝔾 × 𝔾) (s : UltraPower S.F late) : UltraPower.map late (S.hom g) (UltraPower.map late (S.hom g⁻¹) s) = s := by
      obtain ⟨f, rfl⟩ := UltraPower.mk_surjective late s
      simp only [UltraPower.map_mk]
      exact congrArg _ (funext fun i => (S.acts.mul ..).symm.trans (by rw [mul_inv_cancel]; exact S.acts.one _))
    refine ⟨S.hom (⟨g, m⟩, ⟨g', m'⟩), S.lifts_hom (⟨g, m⟩, ⟨g', m'⟩), fun D => ⟨fun _ => maps _ D, (OpHom.injective _).injOn, fun s k => ⟨_, maps _ D k, inv _ s⟩⟩,
      fun b const j side => ?_, fun φ ψ => ⟨fun e => (S.hom_y ..).trans (congrArg S.y ((M.hom_x ..).trans (congrArg M.x (Subtype.ext e.symm)))),
        fun e => (S.hom_x ..).trans (congrArg S.x ((M.hom_x ..).trans (congrArg M.x (Subtype.ext e.symm))))⟩⟩
    have fix (g : 𝔾) : M.acts.hom g (S.pair.fixed b) = S.pair.fixed b := by
      rw [S.fixed_eq, M.hom_emb]
      exact congrArg _ (Op.graph_inj.1 (by simpa using fixes_special (𝓖 := 𝓖) g (le g.2) ((ground 𝓖).const const)))
    obtain rfl | rfl := List.mem_pair.1 side
    exacts [(S.hom_y ..).trans (congrArg S.y (fix _)), (S.hom_x ..).trans (congrArg S.x (fix _))]

theorem hasSeparation (le : 𝔾 ≤ special n) (halves : Halves (Size.mixed z m₀) (𝔾.subgroupOf (Diagonal.Label n))) (tests : ∀ Φ ∈ criterion n, ∀ ψ ∈ Φ, ψ.val ∈ V)
    (gen : Powers.Generates (Op (ground 𝓖).k.lin) A) (remote : SeesRemote (S := S.square mem) M.x)
    (facts : @Skoda.Facts L _ _ n _ _ (S.square mem) 𝓖 (Op (ground 𝓖).k.lin) _ S.consts) (frames : HasFrames (S.square mem) 𝓖) :
    ∃ β ∈ 𝓝 1, ∀ θ > 0, (S.square mem).HasSeparation (𝔾.subgroupOf (Diagonal.Label n)) a θ β :=
  @IsTrue.hasSeparation L _ _ n _ (Size.mixed z m₀) _ (S.square mem) 𝓖 (Op (ground 𝓖).k.lin) _ S.consts V M.x γ _
    (S.isTrue mem z m₀ eq le halves tests remote) facts (S.flows_act mem) frames (S.hasRatios mem gen) a rfl

end FormsAsCovers.Blur.True.HodgeSquare
