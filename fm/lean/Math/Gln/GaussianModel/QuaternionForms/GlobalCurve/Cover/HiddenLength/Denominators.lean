import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.HiddenLength.Saturation
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.HiddenLength.HeightGrowthRate

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter Topology
open GaussianFoundations.Sheaf hiding Apart Lies move len box
open GaussianFoundations.Places hiding law
open scoped ENNReal
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} (M : Model N) {ι κ : Type} [Finite ι] [Finite κ]
  {L : Type} [CField L] {φ : OpsIn L Λ} {α : Translations L Z} {F : Λ.Sheaf ι} {r : ℝ} {k : ℕ}

namespace Hidden

theorem exists_move_sat {A : Set Site} (c : A.Countable) (o : On Aᶜ (sat F)) : ∃ g, perm g (sat F) = sat F ∧ Sheaf.Lies Aᶜ (Sheaf.move g F) := by
  obtain ⟨T, t, l⟩ := Sheaf.exists_lies F
  obtain ⟨g, e, d⟩ := Sheaf.Lies.exists_move (lies_sheaf o) c disjoint_compl_left t
  exact ⟨g, by simpa [sat_sheaf (isBundle_sat F)] using congrArg (sat ·) e, Sheaf.Lies.compl (Sheaf.Lies.image l g) d⟩

theorem on_col {S} {u : ι → L} (h : ∀ i, Lies S (u i)) : On S (col φ u) :=
  (On S).map ((On S).inter fun i => (On S).comap (Op.lies_iff.1 ((h i).of fun g e => by rw [← φ.map_smul, e])))

theorem rk_top_le {V : Submodule (Const L)ᵐᵒᵖ (Poly (Const L))} {r} (h : ∀ᶠ k in atTop, Rk (width _ k) V ≤ r) : Rk ⊤ V ≤ r := by
  have m : Monotone (width (Const L)) := fun _ _ l => Finsupp.supported_mono (Set.Iio_subset_Iio l)
  rw [show ⊤ = ⨆ k, width (Const L) k by simp [width, ← Finsupp.supported_iUnion], Rk.iSup_left m.directed_le]
  exact iSup_le fun j => let ⟨k, a, b⟩ := (h.and (eventually_ge_atTop j)).exists; (Rk.mono_left (m b)).trans a

variable [Large Λ] (p : φ.PresentsCover N α) {M}

include p in
theorem exists_sections (f : M.presented F) (o : M.Off (sat F)) (m : Mat ι Unit) (t : (sat F).map m = ⊤) (l : height (F.map m) < r) :
    ∀ᶠ k in atTop, ∃ V, Rk (width (Const L) k) V ≤ .ofReal r ∧ ∀ ψ ∈ V, ∃ s : ι → Poly (Const L), (∀ i, s i ∈ width _ k) ∧
      M.Values (col φ.consts fun q : Fin k × ι => s q.2 q.1) (sat F) ∧ ∀ n, m.app (s · n) () = ψ n := by
  obtain ⟨g, e, a⟩ := exists_move_sat (Set.countable_range _) o
  obtain ⟨κ, _, X, f, x, o, h⟩ := Model.Presented.exists_on (Model.Presented.copy f g) (Set.countable_range _) a
  replace e : X.map f = sat F := by simpa [sat_sheaf x.bdl, e] using congrArg (sat ·) h
  rw [← height_move g, Hom.map_map, ← h, Lin.Sub.map_map, height_map_sheaf _ x.bdl] at l
  rw [← e, Lin.Sub.map_map] at t
  have y := x.inf (M.good_neutral (X := ker (m.comp f)) (by in_class))
  filter_upwards [((tendsto_h1 (isSubbundlePair_bot y.bdl)).eventually_le_const (sub_pos.2 l)).natCast_atTop] with k small
  have S := x.sections o k
  have n : Neutral ((M.Γ k X).map (f.right _)) := Neutral.map S.neutral
  let ext : (Fin k × Unit → Const L) →ₗ[(Const L)ᵐᵒᵖ] Poly (Const L) := ∑ i : Fin k, Finsupp.lsingle i.1 ∘ₗ .proj (i, ())
  have ap v n : ext v n = if h : n < k then v (⟨n, h⟩, ()) else 0 := by
    simp only [ext, LinearMap.sum_apply, Finsupp.finsetSum_apply]
    split
    · rw [Fintype.sum_eq_single ⟨n, ‹_›⟩] <;> simp +contextual [Fin.ext_iff]
    · exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega)
  refine ⟨(vecs φ.consts (((M.Γ k X).map (f.right _)).map (m.right _))).map ext, ?_, ?_⟩
  · have : width (Const L) k ≤ (vecs φ.consts ⊤).map ext := fun v h => ⟨fun q => v q.1, by simp, Finsupp.ext fun n => by simp +contextual [ap, mem_width.1 h]⟩
    grw [Rk.mono_left this, Rk.map_le, p.onto_consts.rk_vecs (by simp) (Neutral.map n)]
    have a := ((S.values.mono inf_le_left le_rfl).inf (.of_le (X := ker (m.comp f)) (S := M.Γ k X ⊓ ker ((m.comp f).right _)) (inf_le_right.trans fun z h => by
      simpa [funext_iff] using h)) o (by in_class)).rk_le (by have := S.neutral; in_class) y.bdl (by in_class)
    have b := rk_exact ((m.comp f).right (Fin k)) (M.Γ k X)
    have c := rk_exact (m.comp f) X
    have d := h0_sub_h1 ⊥ X k; have d' := h0_sub_h1 ⊥ (X ⊓ ker (m.comp f)) k
    rw [show ((M.Γ k X).map (f.right _)).map (m.right _) = (M.Γ k X).map ((m.comp f).right _) by ext; simp]
    simp only [t, exc, top_sup_eq, rk_top, ht_bot, rk_bot, Nat.card_prod, Nat.card_unique, Nat.card_fin, mul_one, Nat.cast_one] at c d d' ⊢
    gcongr; nlinarith [S.rank, h1_nonneg (isSubbundlePair_bot x.bdl) k]
  · rintro _ ⟨v, h, rfl⟩
    obtain ⟨s, h, rfl⟩ := (p.onto_consts.mem_vecs_map n _).1 h
    refine ⟨fun i => ext fun q => s (q.1, i), fun i => mem_width.2 fun n l => by simp [ap, l.not_gt], (S.values.map f).mono (by simpa [ap, col_le]) e.le, fun n => ?_⟩
    by_cases l : n < k <;> simp [ap, l, ← Pi.zero_def]

theorem takes_of_values {s : ι → Poly (Const L)} {X} (w : ∀ i, s i ∈ width _ k) (h : M.Values (col φ.consts fun q : Fin k × ι => s q.2 q.1) X)
    {a : L} (o : a ⫫ M.frame) (i j) (l : ∀ x ∈ X, φ a (x i) = x j) : (M.kernels p).Takes a (s i) (s j) := by
  let e : Unit ⊕ Unit → ι := Sum.elim (fun _ => i) fun _ => j
  refine (M.values_graph p o (s := s ∘ e) fun _ => w _).1 ((h.map (.pull e)).mono (fun x m => ?_) (Lin.Sub.map_le_iff.2 fun x m => ?_))
  · obtain ⟨t, k⟩ := mem_col.1 m
    exact ⟨_, mem_col.2 ⟨t, fun _ => rfl⟩, by simpa [funext_iff] using k⟩
  · simpa [mem_iff_rel, e] using l x m

theorem exists_pairs {a : ι → L} {b : κ → L} (ta : ∀ i, M.tame (φ (a i)).graph) (tb : ∀ i, M.tame (φ (b i)).graph) (reg : ∀ i, Regular φ (a i))
    (oa : a ⫫ M.frame) (ob : b ⫫ M.frame) (d : a ⫫ b) (e : 0 < r) :
    ∀ᶠ k in atTop, ∃ V, Rk (width (Const L) k) V ≤ .ofReal r ∧ ∀ ψ ∈ V, ∃ s ∈ width _ k, ∃ t ∈ width _ k, ψ = s + t ∧
      (∀ i, ∃ χ ∈ width _ k, (M.kernels p).Takes (a i) s χ) ∧ ∀ i, ∃ χ ∈ width _ k, (M.kernels p).Takes (b i) t χ := by
  have on {ι : Type} [Finite ι] {a : ι → L} {S} (h : Lies S a) : On S (col φ (Option.elim · 1 a)) :=
    on_col (Option.rec lies_one h.apply)
  have top {ι : Type} [Finite ι] (a : ι → L) : (col φ (Option.elim · 1 a)).map (coord none) = ⊤ :=
    top_unique fun y _ => mem_coord.2 ⟨_, mem_col.2 ⟨y (), fun _ => rfl⟩, by simp⟩
  obtain ⟨F, G, f, g, sF, sG, small, ap⟩ : ∃ F G, M.presented F ∧ M.presented G ∧ sat F = col φ (Option.elim · 1 a) ∧ sat G = col φ (Option.elim · 1 b) ∧
      loc (F.map (coord none)) ≤ r / 2 ∧ Sheaf.Apart F G := by
    obtain ⟨F, f, sF, l⟩ := exists_saturated (M := M) p (u := (Option.elim · 1 a)) (o := none) rfl (Option.rec (one_mem (M.kernels p).tame) ta)
      (Option.rec (regular_entire p (one_mem _)) reg) (half_pos e)
    obtain ⟨G, g, sG⟩ : M.tame (col φ (Option.elim · 1 b)) := M.tame.map (M.tame.inter fun i => M.tame.comap (i.rec (one_mem (M.kernels p).tame) tb))
    obtain ⟨S, T, -, t, z, x, y⟩ := Indep.exists_countable (X := sat F) (Y := sat G) (d.imp fun _ h => ⟨sF ▸ on h.1, sG ▸ on h.2⟩)
    obtain ⟨π, e, x⟩ := exists_move_sat t (On.compl x z.symm)
    obtain ⟨S, z, s, x⟩ := Sheaf.Lies.exists_countable x
    obtain ⟨ρ, e', y⟩ := exists_move_sat s (On.mono y (Set.subset_compl_comm.1 z))
    refine ⟨_, _, Model.Presented.copy f π, Model.Presented.copy g ρ, by rwa [sat_move, e], by rwa [sat_move, e'], ?_, _, x, y⟩
    rwa [← Hom.map_map, loc, locLen_move]
  have sum {Ω : Lin} (X : Ω.Sub (Option ι)) (Y : Ω.Sub (Option κ)) := Same.map_prod_add X Y (coord none) (coord none)
  have s : sat (F.prod G) = (sat F).prod (sat G) := by simp
  have h : height (F.map (coord none) ⊔ G.map (coord none)) < r := by
    have x := hiddenPart_sup (I := F.map (coord none)) (I' := G.map (coord none)) (ap.imp fun _ h => ⟨Class.map _ h.1, Class.map _ h.2⟩)
    have y := loc_anti (F := F.map (coord none)) (le_sup_left (b := G.map (coord none))) (by simp [sF, top])
    simp only [sheafCorank_unit, Hom.map_map, sF, sG, top, rk_top, Nat.card_unique, Nat.cast_one] at x
    rw [loc, integral_locLen] at y; linarith
  filter_upwards [exists_sections p (M.presented.prod f g) (by rw [s, sF, sG]; exact M.Off.prod (on (apart_frame_iff.1 oa)) (on (apart_frame_iff.1 ob)))
    ((coord none).comp .fst + (coord none).comp .snd) (by rw [s, sum, sF, top, top_sup_eq]) (by rwa [sum])] with k ⟨V, l, h⟩
  refine ⟨V, l, fun ψ m => ?_⟩
  obtain ⟨x, w, v, e⟩ := h ψ m
  rw [s, sF, sG] at v
  refine ⟨x (.inl none), w _, x (.inr none), w _, by ext n : 1; simp [← e], fun i => ⟨_, w _, takes_of_values p w v (oa.apply i) _ (.inl (some i)) fun y m => ?_⟩,
    fun i => ⟨_, w _, takes_of_values p w v (ob.apply i) _ (.inr (some i)) fun y m => ?_⟩⟩
  · obtain ⟨t, e⟩ := mem_col.1 (Lin.Sub.mem_prod.1 m).1; simp [← e]
  · obtain ⟨t, e⟩ := mem_col.1 (Lin.Sub.mem_prod.1 m).2; simp [← e]

end Hidden
open Hidden
variable [Large Λ] (p : φ.PresentsCover N α)

theorem Model.rules_finite {a : L} (t : a ∈ (M.kernels p).tame) (o : a ⫫ M.frame) : Rk ⊤ ((M.kernels p).dom a) ≠ ∞ := by
  obtain ⟨F, f, s⟩ := (M.mem_tame p).1 t
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rk_top_le <| (exists_sections p f (s ▸ M.off_graph.2 o) .fst (by simp [s]) (lt_add_one _)).mono
    fun k ⟨V, l, h⟩ => (Rk.anti_right fun ψ m => ?_).trans l)
  obtain ⟨x, w, v, e⟩ := h ψ m
  obtain rfl : x (.inl ()) = ψ := by ext n : 1; simp [← e]
  exact Submodule.subset_span ⟨_, (M.values_graph p o w).1 (s ▸ v)⟩

theorem Model.rules_hidden {m n : ℕ} {a : Fin m → Entire L} {b : Fin n → L} (ta : ∀ i, (a i : L) ∈ (M.kernels p).tame) (tb : ∀ i, b i ∈ (M.kernels p).tame)
    (oa : a ⫫ M.frame) (ob : b ⫫ M.frame) (d : a ⫫ b) : Rk ⊤ ((⨅ i, (M.kernels p).dom (a i)) ⊔ ⨅ i, (M.kernels p).dom (b i)) = 0 := by
  have c {S} (h : Lies S a) : Lies S fun i => (a i : L) := lies_pi.2 fun i => CSubring.Ty.lies_coe.2 (h.apply i)
  refine le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε e _ => rk_top_le ?_)
  filter_upwards [exists_pairs p ta tb (fun i => regular_entire p (a i).mem) (oa.imp fun _ => .imp_left c) ob (d.imp fun _ => .imp_left c) (NNReal.coe_pos.2 e)] with k ⟨V, l, h⟩
  refine (Rk.anti_right fun ψ m => ?_).trans (l.trans (by simp))
  obtain ⟨s, -, t, -, rfl, x, y⟩ := h ψ m
  exact Submodule.add_mem_sup (Submodule.mem_iInf _ |>.2 fun i => Submodule.subset_span ((x i).imp fun _ => And.right))
    (Submodule.mem_iInf _ |>.2 fun i => Submodule.subset_span ((y i).imp fun _ => And.right))

end QuaternionForms.Global.Export
