import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.Order
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms

namespace GaussianFoundations.SlidingFunctions.Projection
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology
variable {L : Lin} [World L] {S U V : Set Site} {F y y' z w c c' : L.SubspaceFlag}

def Off (U : Set Site) (X : L.Sub Unit) : Prop := Neutral X ∧ On Uᶜ X

theorem factors_off (U) : Factors (Off (L := L) U) (On U ·) :=
  have h := factors_on (L := L) (disjoint_compl_left (a := U))
  ⟨(isLat_class _).and h.left, h.right, (closed_neutral _).inter h.closed_left, h.closed_right, fun a => h.rk_inf a.2⟩

theorem off_mid (h : w.In (Off U)) (k : z.In (Off U)) : (mid w z).In (Off U) := h.mid k (factors_off U).left (factors_off U).closed_left
theorem off_add (h : w.In (Off U)) (k : z.In (Off U)) : (w + z).In (Off U) := h.add k (factors_off U).left (factors_off U).closed_left

theorem on_compl_perm {X : L.Sub Unit} {g : Equiv.Perm Site} (h : On Uᶜ X) (e : ∀ s ∈ U, g s = s) : On Uᶜ (perm g X) := by
  simpa only [g.image_compl, Site.image_of_fix e] using On.image h g

theorem off_perm {g : Equiv.Perm Site} (h : w.In (Off U)) (e : ∀ s ∈ U, g s = s) : (w.map (.ofEmb (perm g))).In (Off U) :=
  fun t => ⟨(neutral_perm g).2 (h t).1, on_compl_perm (h t).2 e⟩

structure Nearest (U : Set Site) (F y c : L.SubspaceFlag) : Prop where
  on : F.In (On U ·)
  off : c.In (Off U)
  le {w : L.SubspaceFlag} : w.In (Off U) → d2 y (c + F) ≤ d2 y (w + F)

theorem exists_growth (f : F.In (On U ·)) (y : L.SubspaceFlag) :
    ∃ c : L.SubspaceFlag, c.In (Off U) ∧ ∀ w : L.SubspaceFlag, w.In (Off U) → d2 y (c + F) ^ 2 + d2 c w ^ 2 ≤ d2 y (w + F) ^ 2 := by
  have H := factors_off (L := L) U
  let C := {w : Sq (L.Sub Unit) | w.1.In (Off U)}
  have : IsClosed C := (isClosed_in H.closed_left).preimage Sq.continuous_val
  have i : Isometry fun w : C => Sq.mk (w.1.1 + F) := .of_dist_eq fun a b => H.d2_add_right a.2 b.2 f
  obtain ⟨_, ⟨c, rfl⟩, h⟩ := Curved.Strong.exists_min (F := (dist (Sq.mk y) · ^ 2)) (Curved.Nonpos.dist_mid _) (by fun_prop) (fun _ => sq_nonneg _)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨⟨⟨_⟩, off_mid a.2 b.2⟩, congrArg Sq.mk (H.mid_add_right a.2 b.2 f).symm⟩)
    i.isClosedEmbedding.isClosed_range ⟨_, ⟨⟨0⟩, H.left.zero⟩, rfl⟩
  exact ⟨c.1.1, c.2, fun w m => H.d2_add_right c.2 m f ▸ h _ ⟨⟨⟨w⟩, m⟩, rfl⟩⟩

theorem exists_nearest (f : F.In (On U ·)) (y : L.SubspaceFlag) : ∃ c, Nearest U F y c :=
  (exists_growth f y).imp fun _ h => ⟨f, h.1, fun m => le_of_sq_le_sq (le_of_add_le_of_nonneg_left (h.2 _ m) (sq_nonneg _)) (by simp)⟩

namespace Nearest

theorem self (f : F.In (On U ·)) (m : w.In (Off U)) : Nearest U F (w + F) w := ⟨f, m, by simp⟩

variable (h : Nearest U F y c) (h' : Nearest U F y' c')
include h

theorem growth (m : w.In (Off U)) : d2 y (c + F) ^ 2 + d2 c w ^ 2 ≤ d2 y (w + F) ^ 2 := by
  obtain ⟨b, o, g⟩ := exists_growth h.on y
  have e : b = c := d2_eq_zero.1 (by nlinarith [g c h.off, pow_le_pow_left₀ (d2_nonneg ..) (h.le o) 2])
  exact e ▸ g w m

theorem eq (m : w.In (Off U)) (e : d2 y (w + F) = d2 y (c + F)) : c = w := by simpa [e] using h.growth m

theorem unique (k : Nearest U F y w) : c = w := h.eq k.off ((k.le h.off).antisymm (h.le k.off))

include h' in
theorem d2_le : d2 c c' ≤ d2 y y' := by
  have x := d2_cross_le y y' (c + F) (c' + F); have g := h'.growth h.off
  rw [(factors_off U).d2_add_right h.off h'.off h.on] at x; rw [d2_comm c'] at g
  exact not_lt.1 fun l => by linarith [h.growth h'.off, mul_lt_mul_of_pos_right l ((d2_nonneg ..).trans_lt l)]

theorem le_pair (m : z.In (Off U)) : pair y z ≤ pair (c + F) z := by
  have H := factors_off (L := L) U
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun t : ℝ => pair (c + F) z + t * ‖z‖ ^ 2 / 2)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
  have a := pow_le_pow_left₀ (d2_nonneg ..) (h.le (off_add h.off (m.smul H.left t))) 2
  have b := d2_add_sq_le y (c + F) (t • z)
  rw [H.add_right_comm h.off h.on (m.smul H.left t), Flag.norm_smul _ p.le, pair_smul_right _ _ p.le, pair_smul_right _ _ p.le] at b
  exact le_of_mul_le_mul_left (by linarith) p

theorem mean_eq : y.mean = c.mean + F.mean := by
  have e t := h.le_pair ((factors_off U).left.const t)
  simp only [pair_const_right, mean_add] at e; linarith [e 1, e (-1)]

include h' in
theorem mono (l : y ≤ y') : c ≤ c' := by
  have H := factors_off (L := L) U
  have e := inf_sup_add H h.off h'.off h.on
  have s := d2_sort_le l (c + F) (c' + F)
  rw [← e.1, e.2] at s
  exact left_eq_inf.1 (d2_eq_zero.1 (by nlinarith [h.growth (h.off.inf h'.off H.left), h'.growth (h.off.sup h'.off H.left)]))

theorem excess_le (t : ℝ) : excess c 0 t ≤ excess y F t := by
  obtain ⟨b, n⟩ := exists_nearest h.on (y ⊔ F.shift t)
  have l := mean_mono (sup_le (h.mono n le_sup_left) ((self h.on ((factors_off U).left.const t)).mono n (by simp [add_comm _ F])))
  have e (y z : L.SubspaceFlag) : excess y z t = (y ⊔ z.shift t).mean - (z.mean + t) := by
    have := integral_joint_comp y z .id (.add t) fun p => max (p.1 - p.2) 0
    rw [mean_sup, mean_shift]; simp_all [excess, shift, sub_sub]
  simpa [e, n.mean_eq, ← const_zero, ← sub_sub] using l

theorem cost_le {φ} (Y : IsYoung φ) : cost φ c 0 ≤ cost φ y F := Y.cost_differenceMean_mono (fun t _ => h.excess_le t) fun t _ => by
  have e (y z : L.SubspaceFlag) : excess z y t = excess y z (-t) + z.mean - y.mean - t := by
    rw [excess_eq, excess_eq, ← dist_shift _ _ t, dist_comm]; simp; ring
  rw [e, e y, h.mean_eq, mean_zero]; linarith [h.excess_le (-t)]

theorem aut {τ : Aut L} (o : On Uᶜ (Aut.graph τ)) (o' : On Uᶜ (Aut.graph τ⁻¹)) : Nearest U F (τ • y) (τ • c) := by
  have m {τ : Aut L} (o : On Uᶜ (Aut.graph τ)) {w : L.SubspaceFlag} (m : w.In (Off U)) : (τ • w).In (Off U) :=
    fun t => ⟨(in_neutral_aut τ).2 (fun t => (m t).1) t, In.aut (fun t => (m t).2) o t⟩
  have f : τ⁻¹ • F = F := Aut.smul_flag_eq_self o' (by simpa using h.on)
  exact ⟨h.on, m o h.off, fun k => by simpa only [← d2_aut τ⁻¹ (τ • y), aut_add, f, inv_smul_smul] using h.le (m o' k)⟩

variable (o : y.In (On S ·)) (l : U ⊆ S)
include o l

theorem d2_perm {g : Equiv.Perm Site} (e : ∀ s ∈ S, g s = s) (z w : L.SubspaceFlag) :
    d2 (y + z.map (.ofEmb (perm g))) (w.map (.ofEmb (perm g)) + F) = d2 (y + z) (w + F) := by
  have i := Flag.Map.isEmb_ofEmb (ι := Unit) (perm (L := L) g)
  rw [← i.d2 (y + z), i.map_add, i.map_add, o.perm_eq e, h.on.perm_eq fun s m => e s (l m)]

variable (s : S.Countable)
include s

theorem sites : c.In (On S ·) := fun t => (on_iff s).2 fun g e =>
  congr($(h.eq (off_perm h.off fun s m => e s (l m)) (by simpa using h.d2_perm o l e 0 c)) t).symm

theorem add_idle (k : z.In (On V ·)) (d : Disjoint S V) : Nearest (U ∪ V) (F + z) (y + z) c := by
  have f : F.In (On (U ∪ V) ·) := fun t => On.inl (h.on t)
  have g : z.In (On (U ∪ V) ·) := fun t => On.inr (k t)
  have m : c.In (Off (U ∪ V)) := fun t => ⟨(h.off t).1, compl_union U V ▸ On.inter (h.off t).2 (On.compl (h.sites o l s t) d.symm)⟩
  refine ⟨f.add g (isLat_class _) (On.closed _ _), m, fun {w} n => ?_⟩
  rw [← (factors_off _).add_assoc m f g, ← (factors_off _).add_assoc n f g, (factors_on disjoint_compl_left).d2_add_right (z := w + F)
    (fun t => On.compl (o t) d.symm) (In.add (fun t => On.mono (n t).2 (by simp)) (fun t => On.compl (h.on t) (d.mono_left l).symm)
      (isLat_class _) (On.closed _ _)) k]
  exact (d2_add_le ..).trans (h.le fun t => ⟨(n t).1, On.mono (n t).2 (by simp)⟩)

theorem le_add (k : z.In (On Sᶜ ·)) (e : z.mean = 0) (m : w.In (Off U)) : d2 y (c + F) ≤ d2 (y + z) (w + F) := by
  suffices ∀ n : ℕ, d2 y (c + F) ≤ d2 (y + z) (w + F) + (3 / 4) ^ n * ‖z‖ by
    simpa using ge_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).const_add _) this
  intro n
  induction n generalizing z w with
  | zero => grw [h.le m, d2_triangle y (y + z), d2_comm y, d2_add_self]; linarith
  | succ n ih =>
    obtain ⟨T, u, t, k'⟩ := k.exists_countable
    obtain ⟨g, f, d⟩ := exists_copy s t t (disjoint_compl_right.mono_right u)
    have i := Flag.Map.isEmb_ofEmb (ι := Unit) (perm (L := L) g)
    have m' := off_perm m fun s m => f s (l m)
    have a : (z.map (.ofEmb (perm g))).In (On Sᶜ ·) := fun t => on_compl_perm (k t) f
    have b : ‖mid z (z.map (.ofEmb (perm g)))‖ ≤ 3 / 4 * ‖z‖ := le_of_sq_le_sq (by
      rw [norm_mid_sq, (factors_on d).pair_eq k' (k'.on_image g), e, i.norm]; linarith [sq_nonneg ‖z‖]) (by simp)
    have q := (factors_on disjoint_compl_right).mid_add o k o a
    rw [mid_self] at q
    grw [ih (k.mid a (isLat_class _) (On.closed _ _)) (by simp [i.mean, e]) (off_mid m m'), b, ← q, ← (factors_off U).mid_add_right m m' h.on,
      d2_mid_mid_le, h.d2_perm o l f]
    apply le_of_eq; ring

theorem add (k : z.In (Off S)) (e : z.mean = 0) : Nearest U F (y + z) (c + z) :=
  have m : z.In (Off U) := fun t => ⟨(k t).1, On.mono (k t).2 (by simpa)⟩
  ⟨h.on, off_add h.off m, fun n => (factors_off U).add_right_comm h.off h.on m ▸ (d2_add_le ..).trans (h.le_add o l s (fun t => (k t).2) e n)⟩

end GaussianFoundations.SlidingFunctions.Projection.Nearest
