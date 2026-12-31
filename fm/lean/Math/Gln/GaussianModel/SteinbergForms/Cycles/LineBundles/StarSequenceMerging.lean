import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.LocalMaps
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.SurjectiveMerging
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StageExistence
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.Main
import Gln.GaussianModel.SteinbergForms.Cycles.Ultrapowers

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Stars
open GaussianFoundations.Laurent (Op)
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {G : DimGroup} {ι J I κ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable I] [Fintype κ] {U W : Set Site}

namespace Stage
variable {X : Stage G ι} {R : X.Roots} {M T : X.Root} {s : X.Star J} {x : κ → Op X.Big} {π : I → Op X.Big} {c : X.Big.Sub Unit} {c' Z K : X.Seq Unit}

theorem Star.le_null {ξ} {π : Op X.Big} (g : s.pad.Gives (U ∪ T.sites) ξ (row x)) (d : Disjoint (U ∪ T.sites) s.pad.sites) (du : Disjoint T.sites U)
    (o : On U π.graph) (q : ∀ i, On U (K i)) (l : ulim X.𝒰 K ≤ π.ker)
    (h : ∀ᶠ i in X.𝒰, (X.vars i).const (Z i) ∧ ∀ᶠ β in thins G ι, Z i ≤ s.pad.ker i ⊔ K i ⊔ (X.vars i).K (T.tuple i) β) :
    (ulim X.𝒰 fun i => (mat (ξ i)).preimage ((Z i ⊔ s.starSequenceRelations T i).pow _) ⊓ (T.tuple i).space.pow κ) ≤ T.null (π * x ·) := by
  have t := s.sees (R := T) (by sites)
  have oξ (i) : On _ (mat (ξ i)).graph := hasMap_mat (g.off i)
  have g' := g.mono Set.subset_union_right
  have ok (i) : On T.sitesᶜ ((s.pad.ker i ⊔ K i).pow (Unit × Fin (s.pad.n i))) := by sites [s.pad.on_ker i, q i]
  refine le_trans ((T.le_sections fun i => (hasMap_mat (g'.off i)).preimage (ok i)).2 fun ε p => ?_) (T.sections_mono ?_)
  · filter_upwards [h, t.const] with i h c
    obtain ⟨δ, z, e⟩ := exists_pos_mul_lt p (Nat.card (Unit × Fin (s.pad.n i)) * (T.tuple i).unit)
    obtain ⟨A, a, n, k⟩ := t.thin i z
    filter_upwards [h.2, k] with β j k
    refine ⟨_, Class.inf _ ((hasMap_mat (g.const i)).preimage (Class.pow _ (Class.sup _ h.1 c))) (Class.pow _ (T.const_tuple i)), inf_le_right, ?_⟩
    have := (T.tuple i).unit_pos
    grw [excess_self₃, zero_add, Vars.share_preimage _ _ (Root.off (hasMap_mat (g'.off i))) (Root.off (ok i)), inf_comm, Lin.Map.image_inf_preimage, g'.image,
      Vars.share_le_add _ _ (Root.off (Class.sup _ (Class.pow _ a) (ok i))) (Root.off (ok i)) (inf_le_of_left_le inf_le_right),
      Vars.share_of_le _ _ _ (by grw [inf_le_right, j, k]; simp only [pow_sup]; order), Jets.excess_sup_self₈, excess_pow₄, ← le_sup_left, n]
    linarith
  simp only [pow_sup, fun i => preimage_sup_pow (f := mat (ξ i)) (Z := K i) (A := (s.pad.ker i).pow _) (by sites [oξ i, q i]) (by sites [s.pad.on_ker i, q i]), ultralimit_sup,
    ← g.ker, ultralimit_pow]
  refine sup_le (fun v m => ?_) fun v m => ?_ <;> simp only [Lin.Map.mem_preimage, Lin.Sub.mem_bot, mat_apply, Laurent.unit_fun_eq, Matrix.of_apply, Pi.zero_apply] at m ⊢
  · simpa using congr(π $m)
  exact Finset.sum_eq_zero fun k _ => by rw [commute (y := x k) (On.inl o) (g.on d () k), Op.mul_apply, Op.mem_ker.1 (l (mem_pow.1 m k)), map_zero]

theorem Merges.exists_seq (h : Merges U W M T s x c (ulim X.𝒰 c')) (hc : ∀ i, (X.vars i).const (c' i) ∧ On W (c' i)) (iso : R.HasIsos)
    (hπ : ∀ k, X.field (π k).graph ∧ On U (π k).graph) (one : 1 ∈ Set.range π) : ∃ f : ∀ i, (X.E i).Map (Unit × Fin (s.pad.n i)) Unit,
      (∀ i, ((X.vars i).const.toClass ⊓ On Uᶜ).HasMap (f i)) ∧ (ulim X.𝒰 fun i => (f i).image ((c' i ⊓ (T.tuple i).space ⊓ s.pad.space i).pow _)) = M.space ⊓ c ∧
      ∀ k {Z K : X.Seq Unit}, (∀ i, On U (K i)) → ulim X.𝒰 K ≤ (π k).ker →
        (∀ᶠ i in X.𝒰, (X.vars i).const (Z i) ∧ ∀ᶠ β in thins G ι, Z i ≤ s.pad.ker i ⊔ K i ⊔ (X.vars i).K (T.tuple i) β) →
          (ulim X.𝒰 fun i => (f i).image ((c' i ⊓ (T.tuple i).space ⊓ s.pad.space i ⊓ (Z i ⊔ s.starSequenceRelations T i)).pow _)) ≤ M.Γ (π k).ker := by
  obtain ⟨θ, cθ, oθ, im, test⟩ := h.exists_map iso hπ one
  obtain ⟨wd, mem, len, ⟨u, w⟩, ap, ⟨du, dw⟩, -⟩ := h
  obtain ⟨y, hy, ey⟩ : ∃ y : ∀ i, (X.E i).Map κ Unit, (∀ i, ((X.vars i).const.toClass ⊓ On Uᶜ).HasMap (y i)) ∧ ultralimitMap X.𝒰 y = θ := by
    obtain ⟨f, rfl, m⟩ := exists_mat (P := X.const.toClass ⊓ On Uᶜ) ⟨cθ, oθ⟩
    choose y e n using fun p q => exists_limOp (X.vars · |>.rich) (m p q).1 u (m p q).2
    exact ⟨fun i => mat (.of (y · · i)), fun i => hasMap_mat (n · · i), (mat_limMat _).symm.trans (congrArg mat (Matrix.ext e))⟩
  obtain ⟨ξ, g, -⟩ := Pad.exists_gives (x := row x) (fun _ q => s.mem_forms (mem q)) ((u.union T.countable).union w) (by sites)
    (fun _ q => On.mono (Star.on (mem q)) (by sites)) s.pad.on_space fun _ => le_rfl
  have g' := g.mono (V := T.sites) (by sites)
  have t := s.sees ap
  let N (i) := ((T.tuple i).space ⊓ c' i).pow κ
  have eN : ulim X.𝒰 N = (T.space ⊓ ulim X.𝒰 c').pow κ := by simp [N, Root.space]
  have ot (i) := On.mono (Tuple.on_space _) (T.subset i)
  have od (i) := s.on_starSequence_relations (R := T) i
  have imN (i) : (mat (ξ i)).image (N i) = (mat (ξ i)).range ⊓ (T.tuple i).space.pow _ ⊓ (c' i).pow _ := by
    rw [← g'.image, ← image_inf_pow (by sites [(hc i).2, show On _ (mat (ξ i)).graph from hasMap_mat (g.off i)]) (by sites [(hc i).2, ot i]), ← ShareLe.pow_inf]
  have (i : ℕ) : ∃ l : (X.E i).Map _ κ, ((X.vars i).const.toClass ⊓ On Uᶜ).HasMap l ∧ ((X.vars i).const (s.starSequenceRelations T i) →
      ∀ z ∈ (mat (ξ i)).image (N i) ⊔ (s.starSequenceRelations T i).pow _, l z ∈ N i ∧ mat (ξ i) (l z) - z ∈ (s.starSequenceRelations T i).pow _) := by
    by_cases k : (X.vars i).const (s.starSequenceRelations T i)
    swap; exact ⟨0, .zero, (absurd · k)⟩
    refine (exists_choice_off (Θ := (N i).comap .fst ⊓ ((mat (ξ i)).copair (-1)).preimage ((s.starSequenceRelations T i).pow _)) (X.vars i).rich u
      (Class.inf _ (Class.comap _ (Class.pow _ (Class.inf _ (T.const_tuple i) (hc i).1))) (((hasMap_mat (g.const i)).copair (.neg .one)).preimage (Class.pow _ k)))
      (Class.inf _ (by dsimp only [N]; sites [ot i, (hc i).2]) (((hasMap_mat ((g.mono (by sites)).off i)).copair (.neg .one)).preimage (by sites [od i])))).imp
      fun l h => ⟨h.1, fun _ z m => ?_⟩
    obtain ⟨_, n, d, b, rfl⟩ := Lin.Sub.mem_sup.1 m
    obtain ⟨t, a, rfl⟩ := mem_image.1 n
    generalize mat (ξ i) = f, (s.starSequenceRelations T i).pow (Unit × Fin (s.pad.n i)) = B at b h
    simpa [Lin.Sub.Rel, sub_eq_add_neg, -Pi.add_apply] using! h.2 (f t + d) (mem_map_snd.2 ⟨t, by simpa [Lin.Sub.Rel, -Pi.add_apply] using! And.intro a b⟩)
  choose l cl hl using this
  obtain ⟨r, lim⟩ := (s.exists_rank ap).exists
  have near (Z : X.Seq Unit) : (ulim X.𝒰 fun i => (l i).image ((c' i ⊓ (T.tuple i).space ⊓ s.pad.space i ⊓ (Z i ⊔ s.starSequenceRelations T i)).pow _)) ≤
      ulim X.𝒰 fun i => N i ⊓ ((mat (ξ i)).preimage ((Z i ⊔ s.starSequenceRelations T i).pow _) ⊓ (T.tuple i).space.pow κ) := by
    refine excess_eq_zero₂.1 (le_antisymm ((le_of_tendsto_of_tendsto (tendsto_exc_ultralimit ..) ((lim s.pad.space (fun _ => Finset.inf_mono_fun fun _ _ => Leaf.gen_le ..)
      fun _ => le_rfl).sub (t.tendsto_len g')) ?_).trans (sub_nonpos.2 (mul_le_mul_of_nonneg_right (wd ▸ len) T.unit_pos.le))) (exc_nonneg ..))
    filter_upwards [t.const] with i k
    have sub : (mat (ξ i)).range ⊓ (T.tuple i).space.pow _ ≤ (s.pad.space i ⊓ (T.tuple i).space).pow _ := by grw [g.le, ShareLe.pow_inf]
    have le : (l i).image ((Z i ⊔ s.starSequenceRelations T i).pow _ ⊓ ((mat (ξ i)).image (N i) ⊔ (s.starSequenceRelations T i).pow _)) ≤
        N i ⊓ ((mat (ξ i)).preimage ((Z i ⊔ s.starSequenceRelations T i).pow _) ⊓ (T.tuple i).space.pow κ) := image_le_iff.2 fun z m =>
      have h := hl i k z m.2
      mem_preimage.2 ⟨h.1, mem_preimage.2 (sub_add_cancel (mat (ξ i) (l i z)) z ▸ add_mem (pow_mono (le_sup_right (a := Z i)) h.2) m.1), mem_pow.2 fun q => (mem_pow.1 h.1 q).1⟩
    refine (excess_mono₃ le_rfl le).trans ?_
    grw [Lin.Map.excess_image_le₄, inf_comm (Lin.Sub.pow ..), excess_inf_eq_of_le₂ (by grw [inf_le_right]), inf_le_left (b := Z i ⊔ _), imN]
    refine (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_left (b := (c' i).pow _)) _)).trans ?_
    grw [← sup_inf_pow (by sites [(hc i).2, ot i, (hasMap_mat (g.off i)).image (Class.top _)])
      (by sites [(hc i).2, od i]), inf_comm (c' i), inf_right_comm (T.tuple i).space, inf_comm (T.tuple i).space, ShareLe.pow_inf _ (c' i), excess_inf_inf, excess_self₃,
      Jets.excess_sup_eq_sub₄, sup_eq_left.2 sub, excess_pow₄]
    simp
  have eq (A : ∀ i, Lin.Sub _ _) : (ulim X.𝒰 fun i => ((y i).comp (l i)).image (A i)) = θ.image (ulim X.𝒰 fun i => (l i).image (A i)) := by
    simp only [Lin.Map.image_comp, ultralimit_image, ey]
  simp only [ultralimit_inf (X := N), eN, le_inf_iff] at near
  refine ⟨_, fun i => (hy i).comp (cl i), ?_, fun k Z K o le h => (eq _).trans_le (image_le_iff.2 fun z m => mem_preimage.2 ((test k z ((near Z).1 m)).2
    (Star.le_null (g.mono Set.subset_union_left) (by sites) (by sites) (hπ k).2 o le h ((near Z).2 m))))⟩
  rw [eq, ← im]
  refine (θ.image_mono (by simpa using (near ⊤).1)).antisymm ?_
  obtain ⟨k, e⟩ := one
  have : ulim X.𝒰 N ≤ ulim X.𝒰 fun i => (l i).image ((c' i ⊓ (T.tuple i).space ⊓ s.pad.space i).pow _) ⊔
      N i ⊓ ((mat (ξ i)).preimage ((s.starSequenceRelations T i).pow _) ⊓ (T.tuple i).space.pow κ) := ultralimit_mono₄ (t.const.mono fun i k z m => by
    have n := mem_image.2 ⟨z, m, Eq.refl (mat (ξ i) z)⟩
    obtain ⟨a, b⟩ := hl i k _ (SetLike.le_def.1 le_sup_left n)
    rw [imN] at n
    exact Lin.Sub.mem_sup.2 ⟨_, mem_image.2 ⟨_, mem_pow.2 fun q => ⟨⟨mem_pow.1 n.2 q, mem_pow.1 n.1.2 q⟩, mem_pow.1 (g.le i n.1.1) q⟩, rfl⟩, _,
      Lin.Sub.mem_inf.2 ⟨sub_mem m a, mem_preimage.2 (by rw [map_sub, ← neg_sub]; exact neg_mem b), mem_pow.2 fun q => (mem_pow.1 (sub_mem m a) q).1⟩, add_sub_cancel ..⟩)
  rw [ultralimit_sup, ultralimit_inf, eN, ← t.Γ_eq g'] at this
  grw [this, θ.image_sup]
  refine sup_le le_rfl (le_trans (image_le_iff.2 fun z m => mem_preimage.2 ((test k z m.1).2 (by simpa [e] using m.2))) ?_)
  rw [e, Op.ker_eq_bot.2 Function.injective_id, M.Γ_bot]; exact bot_le

end Stage

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] (v : Vars ι S) {𝒰 : Ultrafilter ℕ}
  (free : (𝒰 : Filter ℕ) ≤ atTop)

abbrev Vars.stage : Stage G ι := Twigs.stage (fun _ => v) free

def Vars.toExtends {S' : Variety (FieldUltrapower 𝒰 Ω) G (ℕ → P)} {F' : S'.Ground} (h : Variety.Ground.IsLim (fun _ => v.toGround) F') :
    (v.stage free).Extends (fun _ => v.toGround) F' :=
  ⟨fun _ => .refl S, .id _, h, fun _ => le_antisymm (fun _ _ _ ⟨_, c, e⟩ => e ▸ c) fun _ _ _ c => ⟨_, c, rfl⟩, fun _ _ => id, fun _ => rfl⟩

@[simps] def Vars.root (T : Tuple Ω G P ι) (m : ∀ j, T.frame j ∈ v.frames) : (v.stage free).Root :=
  ⟨fun _ => T, T.sites, (T.frame · |>.width), T.unit, T.countable, fun _ => le_rfl, fun _ => m, fun _ _ => rfl, fun _ _ => T.disjoint, T.unit_pos, tendsto_const_nhds⟩

instance : (v.stage free).Rooted := ⟨fun p => have ⟨T, m, w, _⟩ := v.toGround.exists_tuple Set.countable_empty p; ⟨v.root free T m, funext w⟩⟩

end SteinbergForms.Twigs
