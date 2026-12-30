import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.Sections
import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.LinearSystems

noncomputable section
namespace GaussianFoundations.Points.Construction.Values
open Filter LineBundle Module Modules Lin.Sub
variable {k : Type} [Field k] [Ground k] {F X Y : Type} [Finite F] [Variety k X] [Variety k Y] {L : Lin} [Ranked L] [Module k L.M] [Linear k L]
  {S S' : Values k L} {w : LPoint Y L} {D D' : DegreeZeroBundleFamily k Y} {ξ η : LineBundle (M k)}

abbrev pts (T : Finset (Tors k)) (i : T) : M k := i.1.1

omit [Ground k] in
theorem pts_injective (T : Finset (Tors k)) : (pts T).Injective := Subtype.val_injective.comp Subtype.val_injective

variable (S w D) in
def Matches : Prop := ∀ ξ : LineBundle (M k), 0 < ξ.deg → ∀ᶠ T in atTop, Subbundle (D.val ξ (pts T)) ∧ w (D.val ξ (pts T)) = S.on ξ T

theorem _root_.GaussianFoundations.Points.Construction.Modules.maps_of_near {G : Type} [Finite G] {E : Y → Submodule k (F → k)} {E' : Y → Submodule k (G → k)}
    {f : Matrix G F k} {o} (a : Subbundle E) (b : Subbundle E') (h : ∀ᶠ p in zariski o, ∀ v ∈ E p, act f v ∈ E' p) (p) : ∀ v ∈ E p, act f v ∈ E' p := by
  have := Fintype.ofFinite G
  obtain ⟨_, n, u, m, e⟩ := a.exists_span.exists
  obtain ⟨d, g, s, ne, h⟩ := h
  refine (e p).trans_le (c := (E' p).comap (actₗ k f)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by_contra fun c => ?_))
  obtain ⟨v, ⟨_, t⟩, r, c⟩ := b.cut c
  rw [finsum_eq_sum_of_fintype] at c
  exact c ((IsForm.sum fun i _ => (IsForm.const_act (m j) f i).mul (t i)).eq_zero_of_open s ne
    (fun q n => mem_perp.1 (r q) _ (h q n _ ((e q).ge (Submodule.subset_span ⟨j, rfl⟩)))) p)

theorem Matches.le (h : S.Matches w D) (p : 0 < ξ.deg) {z : F → Tors k} {E o} (b : Subbundle E) (l : ∀ᶠ p in zariski o, D.val ξ (fun i => z i) p ≤ E p) :
    S ξ z ≤ w E := by
  obtain ⟨U, -, m⟩ := exists_finset z ∅
  obtain ⟨T, ⟨a, e⟩, s⟩ := ((h ξ p).and (eventually_ge_atTop U)).exists
  obtain ⟨f, q⟩ := exists_select k fun i => (⟨z i, s (m i)⟩ : T)
  rw [S.eq_map ξ fun i => s (m i), ← e, map_le_iff]
  refine (w.le_scalarComap f a b (maps_of_near a b (l.mono ?_))).trans fun x => by simp [q]
  rintro p l _ ⟨g, m, rfl⟩
  exact l ⟨g, m, by rw [q]; rfl⟩

theorem Matches.comp {φ : Y → X} {m : Morphism φ} {D : DegreeZeroBundleFamily k X} (h : S.Matches (w.map φ m) D) : S.Matches w (D.comp φ) := fun ξ p =>
  (h ξ p).mono fun _ h => ⟨h.1.comp φ m, (w.map_apply m h.1).symm.trans h.2⟩

variable [CharZero k] [w.Full]

theorem eventually_card (n : ℤ) : ∀ᶠ T : Finset (Tors k) in atTop, n < Nat.card T :=
  (tendsto_card_atTop_atTop.eventually_gt_atTop n.toNat).mono fun _ _ => by simp; omega

theorem eventually_finrank (D : DegreeZeroBundleFamily k Y) (h : 0 < ξ.deg) : ∀ᶠ T : Finset (Tors k) in atTop, ∀ p, finrank k (D.val ξ (pts T) p) = ξ.deg.toNat :=
  (eventually_card _).mono fun T l => D.finrank_val (pts_injective T) l h

variable (S w D) in
private theorem eventually_rk (h : 0 < ξ.deg) : ∀ᶠ T in atTop, Subbundle (D.val ξ (pts T)) → rk (w (D.val ξ (pts T))) = rk (S.on ξ T) := by
  filter_upwards [eventually_finrank D h, eventually_card ξ.deg] with T r l b
  rw [w.rk_eq b (Variety.nonempty Y).some, r, S.rk_on h (by simpa using l.le)]
  simp; exact_mod_cast Int.toNat_of_nonneg h.le

theorem Matches.of_le {U : Y → Submodule k (M k → k)} (pos : 0 ≤ ξ.deg) (le : ∀ p, U p ≤ (ξ * D.δ p).sec) (free : ∀ p s, ∃ f ∈ U p, f s ≠ 0)
    (h : ∀ᶠ T in atTop, let E p := composed (pts T) (scaled (D.ρ p) (U p)); Subbundle E ∧ w E ≤ S.on ξ T) : S.Matches w D := by
  classical
  have span (η : LineBundle (M k)) := have := η.isSystem.finite; Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 this)
  have up (ζ : LineBundle (M k)) (l : 2 * ξ.deg < ζ.deg) : ∀ᶠ T in atTop, Subbundle (D.val ζ (pts T)) ∧ w (D.val ζ (pts T)) = S.on ζ T := by
    filter_upwards [h, eventually_finrank D (ξ := ζ) (by omega), eventually_rk S w D (ξ := ζ) (by omega)] with T ⟨b, s⟩ r t
    obtain ⟨η, rfl⟩ := mul_left_surjective ξ ζ
    obtain ⟨n, g, e⟩ := span η
    obtain ⟨f, q⟩ : ∃ f : Matrix T (Fin n × T) k, ∀ (V : Type) [AddCommGroup V] [Module k V] (x : _ → V), act f x = ∑ j, fun i : T => g j i.1 • x (j, i) :=
      ⟨.of fun i a => if a.2 = i then g a.1 i.1 else 0, by intros; ext; simp [act_apply, Fintype.sum_prod_type]⟩
    have i p : (familySum₂ fun _ : Fin n => composed (pts T) (scaled (D.ρ p) (U p))).map (actₗ k f) = D.val (ξ * η) (pts T) p := by
      rw [DegreeZeroBundleFamily.val, mul_right_comm, ← mul_sec (le p) (free p) (by simpa) (by simp at l ⊢; omega), scaled_eq_mul, scaled_eq_mul, ← mul_assoc, ← e]
      generalize (k ∙ D.ρ p) * U p = V
      refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x m => ?_) (Submodule.map_le_iff_le_comap.2 (Submodule.mul_le.2 fun v a u b => ?_))
      · choose v a b using fun j => mem_composed.1 (mem_piSubmodule.1 m j)
        exact ⟨∑ j, v j * g j, sum_mem fun j _ => Submodule.mul_mem_mul (a j) (Submodule.subset_span (by simp)), by
          ext; simp [q, ← congrFun (b _), mul_comm]⟩
      · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 b
        exact ⟨fun a => c a.1 * v a.2.1, mem_piSubmodule.2 fun j => ⟨_, V.smul_mem (c j) a, rfl⟩, by ext; simp [q, Finset.mul_sum]; congr; ext; ring⟩
    have a := (Subbundle.subbundle_familySum fun _ => b).map f i (by simp [r])
    refine ⟨a, eq_of_le_of_rk_le ?_ (t a).ge⟩
    rw [w.image f (.subbundle_familySum fun _ => b) a i, w.apply_dpi_eq_pi fun _ => b, scalarMap_le_iff_le_scalarComap]
    intro x m; rw [mem_scalarComap, q]
    exact sum_mem fun j _ => S.mul (e.le (Submodule.subset_span ⟨j, rfl⟩)) (s (mem_pi.1 m j))
  intro ζ p
  obtain ⟨η, d⟩ : ∃ η : LineBundle (M k), η.deg = 2 * ξ.deg + 2 := ⟨ξ ^ 2 * ofMap fun p => p, by simp⟩
  obtain ⟨n, g, e⟩ := span η
  filter_upwards [up (ζ * η) (by simp; omega), eventually_finrank D p, eventually_rk S w D p, eventually_card (ζ.deg + 2 * η.deg + D.Δ.deg)] with T ⟨b, s⟩ r t l
  obtain ⟨f, q⟩ := exists_weighted (fun a : Fin n × T => g a.1 a.2.1) Prod.snd
  have i p v : v ∈ D.val ζ (pts T) p ↔ act f v ∈ familySum₂ fun _ : Fin n => D.val (ζ * η) (pts T) p := by
    rw [D.mem_val_iff (pts_injective T) l (generated_of_deg (by omega)), mem_piSubmodule, q, ← e]
    refine ⟨fun h j => h _ (Submodule.subset_span ⟨j, rfl⟩), fun h u m => ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 m
    convert sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ (c j) (h j); simp [Finset.sum_mul, mul_assoc]
  have a : Subbundle (D.val ζ (pts T)) := (Subbundle.const ⊤).inter (.subbundle_familySum fun _ => b) f (by simp only [i]; simp) (by simp [r])
  refine ⟨a, (eq_of_le_of_rk_le (fun x m => ?_) (t a).le).symm⟩
  rw [w.comap_eq f (.subbundle_familySum fun _ => b) a i, w.apply_dpi_eq_pi fun _ => b, s]
  simpa [q] using fun j => S.mul (e.le (Submodule.subset_span ⟨j, rfl⟩)) m

def Covers (S S' : Values k L) (n : ℕ) : Prop :=
  ∀ (ξ) {F : Type} [Finite F] (z : F → Tors k), S' ξ (fun i => n • z i) ≤ S (.pull (fun p : M k => n • p) (by fun_prop) ξ) z

omit [CharZero k] in
theorem tors_onto {n : ℕ} (h : n ≠ 0) : Function.Surjective fun z : Tors k => n • z := fun z =>
  let ⟨p, e⟩ := nsmul_onto h z.1; ⟨⟨p, IsOfFinAddOrder.of_nsmul (n := n) (by rw [show n • p = _ from e]; exact z.2) h⟩, Subtype.ext e⟩

theorem Matches.pull {n : ℕ} (h : S'.Matches w D) (c : S.Covers S' n) (ne : n ≠ 0) : S.Matches w (D.pull ne) := by
  classical
  obtain ⟨ξ, d⟩ : ∃ ξ : LineBundle (M k), ξ.deg = 2 := ⟨_, deg_ofMap_id⟩
  refine .of_le (ξ := cover n ξ) (U := fun p => composed (n • ·) (ξ * D.δ p).sec) (by simp [deg_pull_nsmul, d]) ?_ (fun p s => ?_) ?_
  · rintro p _ ⟨f, m, rfl⟩; exact mem_cast (comp_mem m fun s : M k => n • s) (map_mul ..)
  · obtain ⟨f, m, e⟩ := generated_of_deg (ξ := ξ * D.δ p) (by simp [d]) (n • s); exact ⟨_, ⟨f, m, rfl⟩, e⟩
  have t : Tendsto (Finset.image fun z : Tors k => n • z) atTop atTop := tendsto_atTop_finset_of_monotone (Finset.image_mono _) fun z =>
    (tors_onto ne z).elim fun a e => ⟨{a}, by simp [← e]⟩
  filter_upwards [t.eventually (h ξ (by omega))] with T ⟨b, e⟩
  let a (i : T) : T.image (n • ·) := ⟨_, Finset.mem_image_of_mem _ i.2⟩
  obtain ⟨f, q⟩ := exists_select k a
  have i p : (D.val ξ (pts (T.image (n • ·))) p).map (actₗ k f) = composed (pts T) (scaled ((D.pull ne).ρ p) (composed (n • ·) (ξ * D.δ p).sec)) := by
    simp only [DegreeZeroBundleFamily.val, composed, scaled, ← Submodule.map_comp]; congr 1; ext; simp [q, a, pts]
  have j : Function.Injective (actₗ k f) := fun x y e => funext fun ⟨_, m⟩ => by
    obtain ⟨i, s, rfl⟩ := Finset.mem_image.1 m; simpa [q] using congrFun e ⟨i, s⟩
  have r := b.map f i fun p q => by rw [← i, ← i, ← (Submodule.equivMapOfInjective _ j _).finrank_eq, ← (Submodule.equivMapOfInjective _ j _).finrank_eq, b.rank_eq]
  refine ⟨r, le_trans ?_ (c ξ _)⟩
  rw [w.image f b r i, e, scalarMap_le_iff_le_scalarComap, S'.eq_map ξ (z := fun i : T => n • i.1) fun i => (a i).2]
  exact fun x m => ⟨x, m, by simp [q, a]⟩

theorem Matches.mul {C : Values k L} (h : S.Matches w D) (h' : S'.Matches w D') (d : ∀ ξ η : LineBundle (M k), 0 < ξ.deg → 0 < η.deg →
    ∀ᶠ T in atTop, ∀ x ∈ (S.on ξ T).tens (S'.on η T), (fun i => x (i, i)) ∈ C.on (ξ * η) T) : C.Matches w (D.mul D') := by
  obtain ⟨ξ, t⟩ : ∃ ξ : LineBundle (M k), ξ.deg = 2 := ⟨_, deg_ofMap_id⟩
  refine .of_le (ξ := ξ * ξ ^ 2) (by simp [t]) (fun _ => le_rfl) (fun _ => generated_of_deg (by simp [t])) ?_
  filter_upwards [h ξ (by simp [t]), h' (ξ ^ 2) (by simp [t]), d ξ (ξ ^ 2) (by simp [t]) (by simp [t]),
    eventually_finrank (D.mul D') (ξ := ξ * ξ ^ 2) (by simp [t])] with T ⟨a, e⟩ ⟨b, e'⟩ d r
  obtain ⟨f, q⟩ := exists_select k fun i : T => (i, i)
  have i p : (tensor (D.val ξ (pts T) p) (D'.val (ξ ^ 2) (pts T) p)).map (actₗ k f) = (D.mul D').val (ξ * ξ ^ 2) (pts T) p := by
    simp only [DegreeZeroBundleFamily.val]
    rw [map_tensor_composed (q k), scaled_mul_scaled, mul_sec le_rfl (generated_of_deg (by simp [t])) (by simp [t]) (by simp [t]), mul_mul_mul_comm]; rfl
  have c := (a.tensor b).map f i (by simp [r])
  refine ⟨c, (w.image f (a.tensor b) c i).trans_le ?_⟩
  rw [w.tensor_eq a b, e, e', scalarMap_le_iff_le_scalarComap]
  exact fun x m => by simpa [q] using d x m

end GaussianFoundations.Points.Construction.Values
