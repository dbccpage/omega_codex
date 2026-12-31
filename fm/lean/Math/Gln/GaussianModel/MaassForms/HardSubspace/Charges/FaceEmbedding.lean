import Gln.GaussianModel.MaassForms.HardSubspace.Charges.Tails
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Defs
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Endomorphisms

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Split Lin.Sub Equiv
open GaussianFoundations.TestsBoundedBy (move even odd)
open scoped symmDiff
variable {L : Lin} [World L] {ι H s : Type} [Finite ι] [Group H] [Fintype s] [DecidableEq s]

theorem isEmb_aut (τ : Aut L) : (Aut.toMap τ).IsEmb := ⟨⟨Aut.rk_smul τ⟩, Aut.smul_inf τ⟩

def Conjugates (g : Perm (s → Bool)) (I J : Finset s) : Prop := ∀ x y, g (I.piecewise x y) = J.piecewise (g x) (g y)

omit [Fintype s] in
theorem Conjugates.inv {g I} {J : Finset s} (h : Conjugates g I J) : Conjugates g⁻¹ J I := fun x y => g.injective (by simp [h _ _])

variable (L s) in
structure Rough (B ε : ℝ) where
  gate : Perm (s → Bool) →* Aut L
  y : Finset s → L.SubspaceFlag
  neutral (I) : (y I).In (Neutral ·)
  bounded (I) : ∃ b, y I (-b) = ⊤ ∧ y I b = ⊥
  side (I J) : |d2 (y I) (y J) ^ 2 - (I ∆ J).card| ≤ ε
  edge {I J} : (I ∆ J).card = 1 → Under B (y I) (y J)
  gate_smul_le_shift {g I J} : Conjugates g I J → gate g • y I ≤ (y J).shift ε

variable (swaps : (Neutral : Class L).HasSwaps)
include swaps

theorem exists_down {E' E : L.Sub ι} (e' : Neutral E') (e : Neutral E) (l : E' ≤ E) (r : rk E - rk E' = 1) (g : H →* L.Map ι ι)
    (n : ∀ γ, Neutral.HasMap (g γ)) (k' : ∀ γ, ∀ x ∈ E', g γ x ∈ E') (k : ∀ γ, ∀ x ∈ E, g γ x ∈ E) :
    ∃ (τ : H →* Aut L) (R : L.Sub (ι ⊕ Unit)), Neutral R ∧ GraphIso R E' E ⊥ ⊤ ∧ ∀ γ X, τ γ • R.relImage X ≤ R.relImage ((g γ).image X) := by
  obtain ⟨R, m, i⟩ := (Galois.SubField.Rich.of_hasSwaps (Integers.hasPackings le_rfl) swaps le_rfl).exists_graphIso
    (F' := (⊥ : L.Sub Unit)) (F := ⊤) e' e Neutral.bot Neutral.top l le_top (by simpa)
  replace m : Neutral R := m
  have ex γ : ∃ f : End L, Neutral.HasMap f ∧ ∀ {x u}, R.Rel x u → R.Rel (g γ x) (f u) := by
    let G := R.relComp ((g γ).graph.relComp R.relSymm)
    have up {x u} (h : R.Rel x u) : ∃ v, G.Rel u v ∧ R.Rel (g γ x) v :=
      (i.mem_source.1 (k γ x (i.mem_source.2 ⟨u, h⟩))).imp fun v a => ⟨rel_relComp.2 ⟨_, rel_relComp.2 ⟨x, by simpa⟩, a⟩, a⟩
    refine ⟨.ofGraph G (top_unique fun u t => mem_map_fst.2 ((up (i.mem_target.1 t).choose_spec).imp fun _ => And.left)) (bot_unique fun v h => ?_), ?_, fun h => ?_⟩
    · obtain ⟨_, d, b⟩ := rel_relComp.1 (mem_comap_inr.1 h)
      obtain ⟨x, a, c⟩ := rel_relComp.1 d
      obtain rfl := Lin.Map.rel_graph.1 c
      exact i.mem_slack.2 (by simpa using b.sub (i.mem_kernel.1 (k' γ x (i.mem_kernel.2 (rel_relSymm.1 a)))))
    · rw [Class.HasMap, Lin.Map.graph_ofGraph]; exact Neutral.relComp m (Neutral.relComp (n γ) (Neutral.relSymm m))
    · obtain ⟨v, a, b⟩ := up h; convert b; exact Lin.Map.rel_graph.1 (by rwa [Lin.Map.graph_ofGraph])
  choose f nf rel using ex
  have eq {x u v} (a : R.Rel x u) (b : R.Rel x v) : u = v := sub_eq_zero.1 (i.mem_slack.2 (by simpa using a.sub b))
  choose x h using fun u => i.mem_target.1 (mem_top (x := u))
  refine ⟨toAut ⟨⟨f, Lin.Map.ext fun u => eq (rel 1 (h u)) (by simpa using h u)⟩, fun γ δ => Lin.Map.ext fun u =>
    eq (rel _ (h u)) (by simpa using rel γ (rel δ (h u)))⟩ nf, R, m, i, fun γ X => smul_le.2 fun u a => ?_⟩
  obtain ⟨x, a, b⟩ := mem_relImage.1 a
  exact mem_relImage.2 ⟨_, Lin.Map.mem_image.2 ⟨x, a, rfl⟩, rel γ b⟩

theorem exists_pack [Nonempty ι] (act : H →* Perm ι) : ∃ (τ : H →* Aut L) (f : Flag.Map (L.Sub ι) (L.Sub Unit)), f.Scales (Nat.card ι)⁻¹ ∧
    (∀ X Y, f (X ⊓ Y) = f X ⊓ f Y) ∧ (∀ X, Neutral X → Neutral (f X)) ∧ ∀ γ X Y, (∀ x ∈ X, x ∘ (act γ).symm ∈ Y) → τ γ • f X ≤ f Y := by
  obtain ⟨Φ, p, n⟩ := World.exists_packing (L := L) ι
  have nm {ι : Type} [Finite ι] e {X : L.Sub ι} (h : Neutral X) : Neutral (move e X) := let ⟨g, k⟩ := TestsBoundedBy.exists_move_eq e X; k ▸ (neutral_perm g).2 h
  obtain ⟨τ, R, m, i, k⟩ := exists_down swaps (E := (move odd (packBase Φ)).pow ι) Neutral.bot (Neutral.pow (nm _ (Neutral.packBase n))) bot_le
    (by simp [-Hom.map_packBase, p.rk_base, Nat.card_pos.ne']) ⟨⟨fun γ => .ofMat (.pull (act γ).symm), by ext; simp [← Perm.inv_def]⟩, fun _ _ => by ext; simp [← Perm.inv_def]⟩
    (by simp) (by simp [Pi.zero_def]) (by simp +contextual)
  have r (X : L.Sub ι) : rk (R.relImage (move even X)) = (Nat.card ι : ℝ)⁻¹ * rk X := by
    rw [i.rk_relImage, excess_bot₂, rk_inf_pow (On.indep (on_move ..) (on_move ..) (by simp [Set.disjoint_left]))]; simp [-Hom.map_packBase, p.rk_base, mul_comm]
  refine ⟨τ, .ofScale _ (fun _ _ l => relImage_mono le_rfl ((move even).mono l)) (top_unique (i.relImage_source.ge.trans (relImage_mono le_rfl (by simp)))) _ r,
    ⟨by simp, r⟩, fun X Y => (congrArg R.relImage ((move even).map_inf X Y)).trans (i.relImage_inf bot_le _), fun X x => Neutral.relImage m (nm _ x), fun γ X Y h => (k ..).trans (relImage_mono le_rfl ?_)⟩
  exact (Lin.Map.image_ofMat ..).trans_le (map_le_iff.2 ((move even).le_comap fun x m => by simpa [Function.comp_def] using h x m))

omit swaps [Fintype s] in
theorem exists_face {t : Type} [DecidableEq t] (e : s ↪ t) : ∃ φ : Perm (s → Bool) →* Perm (t → Bool), ∀ {g I J}, Conjugates g I J → Conjugates (φ g) (I.map e) (J.map e) := by
  let F (g : Perm (s → Bool)) (x : t → Bool) := Function.extend e (g (x ∘ e)) x
  have a g x : F g x ∘ e = g (x ∘ e) := Function.extend_comp e.injective ..
  have b g x i (h : ∀ a, e a ≠ i) : F g x i = x i := Function.extend_apply' _ _ _ (by simpa)
  have ext {x y : t → Bool} (a : x ∘ e = y ∘ e) (b : ∀ i, (∀ a, e a ≠ i) → x i = y i) : x = y := funext fun i => by
    by_cases! h : ∃ a, e a = i; exacts [h.choose_spec ▸ congrFun a _, b i h]
  have c (I : Finset s) (x y : t → Bool) : (I.map e).piecewise x y ∘ e = I.piecewise (x ∘ e) (y ∘ e) := by ext; simp [Finset.piecewise]
  refine ⟨MonoidHom.toHomPerm ⟨⟨F, funext fun x => show F 1 x = x from ext (a ..) (b _ _)⟩, fun g h => funext fun x => show F _ x = F g (F h x) from ?_⟩,
    fun {g I J} h x y => show F g _ = (J.map e).piecewise (F g x) (F g y) from ?_⟩
  exacts [ext (by simp [a]) (by simp +contextual [b]), ext (by simp only [a, c, h _ _]) (by simp +contextual [b])]

theorem nonempty_rough {m C ε} (N : NearCube (Neutral : Class L) m C ε) (e : s ↪ Fin m) : Nonempty (Rough L s (C + 1) ε) := by
  have := N.finite; have := N.nonempty
  obtain ⟨φ, t⟩ := exists_face e
  obtain ⟨τ, f, sc, inf, n, k⟩ := exists_pack swaps (N.act.comp φ)
  have card (I J : Finset s) : (I.map e ∆ J.map e).card = (I ∆ J).card := by
    simp only [Finset.map_eq_image, ← Finset.image_symmDiff _ _ e.injective, Finset.card_image_of_injective _ e.injective]
  refine ⟨τ, fun I => (N.y (I.map e)).map f, fun I t => n _ (N.mem ..), fun I => (N.bounded (I.map e)).imp fun _ h => by simp [h], fun I J => ?_,
    fun {I J} c => .of_one (by simp) fun a l => ?_, fun {g I J} h => Flag.le_def.2 fun a => ?_⟩
  · rw [sc.d2_sq_eq fun _ _ => inf .., inv_mul_eq_div, ← card]; exact N.side ..
  · refine ((integrates_beyond _ _ a 0).unique ((integrates_beyond (N.y (I.map e)) (N.y (J.map e)) a 0).mul (Nat.card N.κ)⁻¹) fun t => ?_).trans_le
      ((inv_mul_le_iff₀' (by simp)).2 (N.tail _ _ ((card ..).trans c) a l))
    simp only [excess_eq_rank_sub_rank_inf₂, Flag.map_apply, ← inf, sc.rk_eq, mul_sub]
  · rw [shift_apply]; exact k g _ _ (N.gate _ _ _ (Subtype.ext (Equiv.ext fun x => Prod.ext (t h x.2 x.1) (t h x.1 x.2))) a)

end Maass.HardSubspace₂.Charges
