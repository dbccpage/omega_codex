import Gln.GaussianModel.Varieties.Fibre.FormalJets.OmegaSequence
import Gln.GaussianModel.Varieties.Fibre.FormalJets.Defs
import Gln.GaussianModel.Varieties.Fibre.Cubic.BoundedFamily

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Jets Filter Topology Module Contract Finset
open CategoryTheory hiding Mod

variable {A I : Type} [CommRing A] {X Y : Variety A} {S : Blocks}

def mapPi (Φ : X.Mod ⥤ Y.Mod) [Φ.Additive] {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → X.Mod) : Φ.obj (.pi F) ≅ .pi fun i => Φ.obj (F i) where
  hom := Mod.piLift fun i => Φ.map (Mod.piProj F i)
  inv := Mod.piDesc fun i => Φ.map (Mod.piIncl F i)
  hom_inv_id := Mod.hom_ext fun m => by simpa using sum_map_pi Φ F m
  inv_hom_id := Mod.hom_ext fun m => funext fun i => by
    have (j : ι) : Φ.map (Mod.piProj F i) (Φ.map (Mod.piIncl F j) (m j)) = Φ.map (Mod.piIncl F j ≫ Mod.piProj F i) (m j) := by rw [Φ.map_comp]; rfl
    suffices ∑ j, Φ.map (Mod.piProj F i) (Φ.map (Mod.piIncl F j) (m j)) = m i by simpa
    rw [Fintype.sum_eq_single i fun j n => by rw [this, show Mod.piIncl F j ≫ Mod.piProj F i = 0 from Mod.hom_ext (by simp [n.symm]), Φ.map_zero]; rfl,
      this, show Mod.piIncl F i ≫ Mod.piProj F i = 𝟙 _ from Mod.hom_ext (by simp), Φ.map_id]; rfl

variable [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [e : Embedded X S] [base : Base X] {u s : S.ι → ℕ} {a : ℕ}

def _root_.GaussianVarieties.Contract.Ord.Models (E : Ord X) (a : ℕ) (u : S.ι → ℕ) (M : X.Mod) : Prop := ∃ ν : M ⟶ _, Fibre.Models u a (E.set u) ν

theorem Roomy.unit (R : Roomy X a) (p : ∀ i, 0 < u i) : (Ord.unit X).Models a u (X.O.twist (a • e.unit u)) :=
  ⟨Mod.piLift fun _ => 𝟙 _, nice_line (R.line p), fun _ _ e => congr($e ()), fun _ f _ => iff_of_true trivial ⟨f (), rfl⟩, fun _ _ _ _ _ => id⟩

theorem Models.finrank {E : Ord X} {M} {ν : M ⟶ _} (h : Models u a (E.set u) ν) (b : ℕ) : finrank A (Submodule.span A (E.deg u (b + a : ℕ))) = finrank A (M.deg (b • e.unit u)) := by
  have : Submodule.span A (E.deg u (b + a : ℕ)) = (M.deg (b • e.unit u)).map (ν.hom.restrictScalars A) := (congrArg _ (h.image b)).trans (Submodule.span_eq (.map (ν.hom.restrictScalars A) _))
  rw [this, ← (Submodule.equivMapOfInjective (ν.hom.restrictScalars A) h.inj _).finrank_eq]

theorem Roomy.omega (R : Roomy X a) (p : ∀ i, 0 < u i) {E : Ord X} {M d} (h : E.Models a u M) (l : 2 * a ≤ d) : ∃ K, (E.omega d).Models a u K ∧
    Seq K (.pi fun _ : Fin (finrank A (Submodule.span A (E.deg u d))) => X.O.twist (a • e.unit u)) ((jetOf X u a (d - a)).obj M) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ d by omega)
  obtain ⟨ν, h⟩ := h
  obtain ⟨K, μ, m, s⟩ := h.omega (b := b) R p (by omega)
  exact ⟨K, ⟨μ, m⟩, by rwa [h.finrank, Nat.add_sub_cancel]⟩

theorem regular_of_models {E : Ord X} (h : ∀ n > 0, ∃ M, E.Models a (n • s) M) {d : ℕ} (l : a ≤ d) : E.Regular s d := fun n p b le => by
  obtain ⟨M, ν, h⟩ := h n p
  generalize n • s = u at ν h ⊢
  obtain ⟨b, rfl⟩ : ∃ c : ℕ, b = (c + a : ℕ) := ⟨(b - a).toNat, by omega⟩
  have im (c : ℕ) : E.deg u ((b + a : ℕ) + c) = ν.hom '' M.deg (b • e.unit u + c • e.unit u) := by rw [← add_smul, ← h.image, add_right_comm b]; rfl
  refine ⟨fun f r n m => ?_, fun c x hx f m => ?_, fun c m z => ?_⟩
  · replace m := (h.image b).ge ((Submodule.span_le (p := .map (ν.hom.restrictScalars A) _)).2 (h.image b).le m)
    have := base.flat
    have k (i) : f i ∈ X.deg (((b + a : ℕ) : ℤ) • e.unit u) := Set.mem_of_eq_of_mem (smul_right_injective X.A n ((X.O.proj_of_mem (m.2 i)).symm.trans (map_smul ..))) (X.O.proj_mem ..)
    exact ⟨h.sat b (by simpa only [natCast_zsmul] using k) n m.1, k⟩
  · obtain ⟨v, hm, rfl⟩ := (h.image b).le m
    exact ((im c).ge ⟨x • v, M.smul_mem' hx (show _ ∈ M.deg (b • e.unit u) from hm), ν.hom.map_smul ..⟩).1
  · choose v hv eq using fun T => (im #T).le (m T)
    obtain rfl : ν.hom ∘ v = c := funext eq
    obtain ⟨w, hw, rfl⟩ := exists_koszul (e.axes u) (fun _ => h.nice.at (add_mem (e.smul_mem_cone ..) (e.smul_mem_cone ..))) hv
      (funext fun T => h.inj (congr($((Koszul.d_comp _ ν.hom v).symm.trans z) T).trans (map_zero _).symm))
    exact ⟨ν.hom ∘ w, fun T => (im #T).ge ⟨_, hw T, rfl⟩, Koszul.d_comp _ ν.hom w⟩

variable (X) in
theorem exists_card_word (w) : ∃ C ≥ (0 : ℝ), ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → Fintype.card (Word X u w) ≤ C * S.vol (u ·) ^ w.length := by
  induction w with
  | nil => exact ⟨1, by simp⟩
  | cons d w ih =>
    obtain ⟨⟨C, c, ih⟩, D, h⟩ := ih, exists_basis X d
    refine ⟨|D| * C, by positivity, fun u p => ?_⟩
    obtain ⟨β, b, l⟩ := h u p (d • fun k => (u k : ℤ)) (by simp)
    have v : 0 ≤ S.vol (u ·) := prod_nonneg fun _ _ => by positivity
    rw [← finrank_eq_card_basis b, map_nsmul] at l
    refine le_of_eq_of_le ?_ ((mul_le_mul (l.trans (mul_le_mul_of_nonneg_right (le_abs_self D) v)) (ih u p) (by positivity) (by positivity)).trans_eq ?_)
    · rw [← Nat.cast_mul]; exact congrArg _ ((Fintype.card_prod ..).trans (congrArg (· * _) (Fintype.card_fin _)))
    · rw [List.length_cons]; ring

theorem exists_finrank_le (E : Ord X) (d : ℕ) : ∃ C : ℝ, ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → finrank A (Submodule.span A (E.deg u d)) ≤ C * S.vol (u ·) ^ (E.word.length + 1) := by
  obtain ⟨C, -, h⟩ := exists_card_word X (d :: E.word)
  refine ⟨C, fun u p => le_trans (Nat.cast_le.2 ?_) (h u p)⟩
  refine (Submodule.finrank_mono (t := ((X.deg (d • e.unit u)).subtype.compLeft (Word X u E.word)).range)
    (Submodule.span_le.2 fun f m => ⟨fun i => ⟨f i, natCast_zsmul (e.unit u) d ▸ m.2 i⟩, rfl⟩)).trans ((LinearMap.finrank_range_le _).trans ?_)
  rw [finrank_pi_fintype]
  exact le_of_eq (.trans (by simp [mul_comm]) (Fintype.card_prod (Index X u d) (Word X u E.word)).symm)

theorem vol_pos (p : ∀ i, 0 < u i) : 0 < S.vol (u ·) := prod_pos fun i _ => pow_pos (Nat.cast_pos.2 (p i)) _

theorem tendsto_hilbert {𝒩 : Ultrafilter ℕ} (h : ∀ᶠ n in 𝒩, 0 < n) (p : ∀ i, 0 < s i) (E : Ord X) (d : ℕ) :
    Tendsto (fun n : ℕ => finrank A (Submodule.span A (E.deg (n • s) d)) / S.vol (fun k => (n • s) k) ^ (E.word.length + 1)) 𝒩 (𝓝 (E.hilbert 𝒩 s d)) :=
  have ⟨C, l⟩ := exists_finrank_le E d
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (𝒩.map _) (h.mono fun n q =>
    have q (i) : 0 < (n • s) i := Nat.mul_pos q (p i)
    have v := pow_pos (vol_pos q) (E.word.length + 1)
    ⟨div_nonneg (Nat.cast_nonneg _) v.le, (div_le_iff₀ v).2 (l _ q)⟩)).imp fun _ => And.right

variable (X u a) in
def jetsOf : List ℕ → X.Mod ⥤ X.Mod
  | [] => 𝟭 _
  | d :: w => jetsOf w ⋙ jetOf X u a (d - a)

omit [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] in
theorem Roomy.jets (R : Roomy X a) (p : ∀ i, 0 < u i) : ∀ {w}, (∀ d ∈ w, 2 * a ≤ d) → Gentle (jetsOf X u a w)
  | [], _ => gentle_id
  | d :: _, h => have h := List.forall_mem_cons.1 h; (R.jets p h.2).comp (R.jet p (b := d - a) (by omega))

structure Valuation (u : I → S.ι → ℕ) (l : Filter I) (V : ℕ → (I → X.Mod) → ℝ → Prop) : Prop where
  coker {k} {E F G : I → X.Mod} {r t} : (∀ i, Seq (E i) (F i) (G i)) → V k E r → V k F t → V k G (t - r)
  copies {k j} {E F : I → X.Mod} {r t C : ℝ} {n : I → ℕ} : (∀ i, Nice (E i) ∧ Nice (F i)) → (∀ i, F i ≅ .pi fun _ : Fin (n i) => E i) → (∀ i, n i ≤ C * S.vol (u i ·) ^ j) →
    Tendsto (fun i => n i / S.vol (u i ·) ^ j) l (𝓝 t) → V k E r → V (k + j) F (t * r)

variable {n : I → ℕ} {l : Filter I} [l.NeBot] {V : ℕ → (I → X.Mod) → ℝ → Prop} (h : Valuation (n · • s) l V) {𝒩 : Ultrafilter ℕ} (lim : Tendsto n l 𝒩) (pos : ∀ i, 0 < n i)
  (p : ∀ k, 0 < s k) (R : Roomy X a) (f : (Ord X →₀ ℝ) →ₗ[ℝ] ℝ) {E : Ord X} {M : I → X.Mod} {w : List ℕ}
include h lim pos p R

theorem Valuation.jets_of (C : ℕ → Ord X → I → X.Mod → Prop) (unit : ∀ k i, C k (.unit X) i (X.O.twist (a • e.unit (n i • s))))
    (step : ∀ k E i M d, 2 * a ≤ d → C (k + 1) E i M → ∃ K, C k (E.omega d) i K ∧
      Seq K (.pi fun _ : Fin (finrank A (Submodule.span A (E.deg (n i • s) d))) => X.O.twist (a • e.unit (n i • s))) ((jetOf X (n i • s) a (d - a)).obj M))
    (val : ∀ (E : Ord X) (M : I → X.Mod), (∀ i, C 0 E i (M i)) → V E.word.length M (f (.single E 1))) (m : ∀ i, C w.length E i (M i)) (big : ∀ d ∈ w, 2 * a ≤ d) :
    V (E.word.length + w.length) (fun i => (jetsOf X (n i • s) a w).obj (M i))
      (f ((w.map (Ord.jet 𝒩 s)).prod (.single E 1)) / (∏ k, (S.factor k).d.factorial : ℝ) ^ w.length) := by
  have q (i k) : 0 < (n i • s) k := Nat.mul_pos (pos i) (p k)
  induction w generalizing V f C with
  | nil => simpa [jetsOf] using val E M m
  | cons d w ih =>
    rw [List.forall_mem_cons] at big
    have J (i) := R.jet (q i) (b := d - a) (by omega)
    have ne : (∏ k, (S.factor k).d.factorial : ℝ) ≠ 0 := by positivity
    convert! ih (V := fun k E => V (k + 1) fun i => (jetOf X (n i • s) a (d - a)).obj (E i))
      ⟨fun s => h.coker fun i => (J i).seq (s i), fun nice iso le t v => (Nat.add_right_comm ..) ▸ h.copies (fun i => (nice i).imp (J i).nice (J i).nice)
        (fun i => Functor.mapIso _ (iso i) ≪≫ mapPi ..) le t v⟩ ((∏ k, (S.factor k).d.factorial : ℝ)⁻¹ • f ∘ₗ Ord.jet 𝒩 s d)
      (fun k => C (k + 1)) (fun _ => unit _) (fun _ => step _) (fun E M m => ?_) m big.2 using 1
    · simp only [List.map_cons, List.prod_cons, List.length_cons, End.mul_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]; field_simp; ring
    choose K model seq using fun i => step _ _ _ _ d big.1 (m i)
    obtain ⟨C, le⟩ := exists_finrank_le E d
    have := h.copies (fun i => ⟨nice_line (R.line (q i)), (seq i).middle⟩) (fun _ => .refl _) (fun i => le _ (q i))
      ((tendsto_hilbert (lim.frequently (.of_forall pos)).eventually p E d).comp lim) (val _ _ (unit 0))
    convert! h.coker seq (val _ K model) (zero_add (E.word.length + 1) ▸ this) using 1
    simp [Ord.jet, ne, -Finsupp.smul_single]

theorem Valuation.jets (val : ∀ (E : Ord X) (M : I → X.Mod), (∀ i, E.Models a (n i • s) (M i)) → V E.word.length M (f (.single E 1)))
    (m : ∀ i, E.Models a (n i • s) (M i)) (big : ∀ d ∈ w, 2 * a ≤ d) : V (E.word.length + w.length) (fun i => (jetsOf X (n i • s) a w).obj (M i))
      (f ((w.map (Ord.jet 𝒩 s)).prod (.single E 1)) / (∏ k, (S.factor k).d.factorial : ℝ) ^ w.length) :=
  have q (i k) : 0 < (n i • s) k := Nat.mul_pos (pos i) (p k)
  h.jets_of lim pos p R f (fun _ E i => E.Models a (n i • s)) (fun _ i => R.unit (q i)) (fun _ _ i _ _ l m => R.omega (q i) m l) val m big

end GaussianVarieties.Fibre
