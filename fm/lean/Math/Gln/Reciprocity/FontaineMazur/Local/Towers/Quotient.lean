import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Local.Towers.Riesz
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.TestFunctions

noncomputable section

open MeasureTheory Set Filter Topology

namespace FontaineMazurTheory.Local

open Cover Kernel

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}

variable (K G P) in
structure LieCover where
  H : Type
  [group : Group H]
  [sheetGroup : SheetGroup H]
  law : FrobeniusLaw H
  π : K →* H
  continuous : Continuous π
  surjective : Function.Surjective π
  V : Cover.Places P law
  Q : Form H
  hasCurve : G.HasCurve V Q

namespace LieCover

attribute [instance] group sheetGroup

section

variable {H : Type} [Group H] [SheetGroup H] {f g : Pt H → ℝ}

theorem off_mk (nonneg : 0 ≤ f) (c : Continuous f) (s : HasCompactSupport f) (one : ∀ᶠ x in 𝓝 1, f x = 0) : Off f :=
  { nonneg, continuous := c, hasCompactSupport := s, one_notMem := notMem_tsupport_iff_eventuallyEq.2 one }

theorem off_near (h : Off f) : ∀ᶠ x in 𝓝 1, f x = 0 := notMem_tsupport_iff_eventuallyEq.1 h.one_notMem

theorem off_zero : Off (0 : Pt H → ℝ) := off_mk le_rfl continuous_const .zero (.of_forall fun _ => rfl)

theorem off_add (h : Off f) (k : Off g) : Off (f + g) :=
  off_mk (add_nonneg h.nonneg k.nonneg) (h.continuous.add k.continuous) (h.hasCompactSupport.add k.hasCompactSupport) <| by
    filter_upwards [off_near h, off_near k] with x a b; simp [a, b]

theorem off_sub (h : Off f) (k : Off g) (le : g ≤ f) : Off (f - g) :=
  off_mk (sub_nonneg.2 le) (h.continuous.sub k.continuous) (h.hasCompactSupport.sub k.hasCompactSupport) <| by
    filter_upwards [off_near h, off_near k] with x a b; simp [a, b]

theorem off_smul (h : Off f) {a : ℝ} (ha : 0 ≤ a) : Off (a • f) :=
  off_mk (smul_nonneg ha h.nonneg) (h.continuous.const_smul a) (h.hasCompactSupport.mul_left (f := fun _ => a)) <|
    (off_near h).mono fun x e => by simp [e]

theorem off_reflect (h : Off f) : Off (reflect f) :=
  off_mk (fun x => mul_nonneg (by positivity) (h.nonneg _))
    ((Pt.continuous_frequency.inv₀ fun x => x.frequency_pos₂.ne').mul (h.continuous.comp continuous_inv))
    (h.hasCompactSupport.comp_homeomorph (.inv _)).mul_left <|
    ((continuous_inv.tendsto' (1 : Pt H) 1 inv_one).eventually (off_near h)).mono fun x e => by simp [reflect, e]

theorem off_right (h : IsTestDivisor f) {x : Pt H} (off : x ∉ tsupport f) : Off (right x f) :=
  off_mk (fun _ => mul_nonneg (by positivity) (h.nonneg _))
    (continuous_const.mul (h.continuous.comp (continuous_mul_const x)))
    (h.hasCompactSupport.comp_homeomorph (.mulRight x)).mul_left <|
    (((continuous_mul_const x).tendsto' 1 x (one_mul x)).eventually (notMem_tsupport_iff_eventuallyEq.1 off)).mono
      fun y e => by simp [Cover.right, e]

theorem isKernel_congr {law : FrobeniusLaw H} {V : Cover.Places P law} {Q κ κ'} (h : IsKernel G V Q κ)
    (e : ∀ {f}, Off f → κ' f = κ f) : IsKernel G V Q κ' :=
  { h with
    nonneg o := (h.nonneg o).trans_eq (e o).symm
    map_add o o' := by rw [e o, e o', e (off_add o o'), h.map_add o o']
    map_smul o ha := by rw [e o, e (off_smul o ha), h.map_smul o ha]
    map_reflect o := by rw [e o, e (off_reflect o), h.map_reflect o]
    size_le o t := by rw [e o]; exact h.size_le o t
    thin C := (h.thin C).mono fun d t S hS D x hD hx => by rw [e (off_right hD.toIsTestDivisor hx)]; exact t hS hD hx }

theorem hasCompactSupport_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {q : X → Y}
    (hq : IsProperMap q) {f : Y → ℝ} (h : HasCompactSupport f) : HasCompactSupport (f ∘ q) :=
  .intro (hq.isCompact_preimage h) fun _ m => image_eq_zero_of_notMem_tsupport (f := f) m

theorem off_comp {H' : Type} [Group H'] [SheetGroup H'] {q : H' →* H} (hq : Continuous q) (h : Off f) :
    Off fun x : Pt H' => f ⟨x.u, q x.sheet⟩ :=
  have pr : IsProperMap fun x : Pt H' => Pt.mk x.u (q x.sheet) :=
    ((Pt.isometryProd (K := H)).symm.toHomeomorph.isProperMap.comp (isProperMap_id.prodMap hq.isProperMap)).comp
      (Pt.isometryProd (K := H')).toHomeomorph.isProperMap
  off_mk (fun _ => h.nonneg _) (h.continuous.comp pr.continuous) (hasCompactSupport_comp pr h.hasCompactSupport) <|
    (pr.continuous.tendsto' 1 1 (by ext <;> simp)).eventually (off_near h)

end

variable (c d : LieCover K G P) {F : Pt K → ℝ}

theorem isProperMap : IsProperMap (project c.π) :=
  ((Pt.isometryProd (K := c.H)).symm.toHomeomorph.isProperMap.comp (isProperMap_id.prodMap c.continuous.isProperMap)).comp
    (TowerGroup.isometryProd (K := K)).toHomeomorph.isProperMap

theorem onto : Function.Surjective (project c.π) := fun y =>
  have ⟨k, e⟩ := c.surjective y.sheet
  ⟨⟨y.u, k⟩, Pt.ext rfl e⟩

theorem tsupport_subset (f : Pt c.H → ℝ) : tsupport f ⊆ project c.π '' tsupport (f ∘ project c.π) :=
  closure_minimal (c.onto.forall.2 fun x h => ⟨x, subset_tsupport _ h, rfl⟩) (c.isProperMap.isClosedMap _ (isClosed_tsupport _))

theorem isOff {f : Pt c.H → ℝ} (h : Off f) : IsOff (f ∘ project c.π) :=
  ⟨fun _ => h.nonneg _, h.continuous.comp c.isProperMap.continuous, hasCompactSupport_comp c.isProperMap h.hasCompactSupport,
    notMem_tsupport_iff_eventuallyEq.2 <| (c.isProperMap.continuous.tendsto' 1 1 (map_one _)).eventually (off_near h)⟩

theorem exists_hom (le : c.π.ker ≤ d.π.ker) :
    ∃ q : c.H →* d.H, Continuous q ∧ Function.Surjective q ∧ ∀ k, q (c.π k) = d.π k := by
  have e k : c.π.liftOfSurjective c.surjective ⟨d.π, le⟩ (c.π k) = d.π k := c.π.liftOfRightInverse_comp_apply ..
  exact ⟨_, (c.continuous.isClosedMap.isQuotientMap c.continuous c.surjective).continuous_iff.2 (d.continuous.congr fun k => (e k).symm),
    d.surjective.forall.2 fun k => ⟨_, e k⟩, e⟩

def Has (F : Pt K → ℝ) : Prop := ∃ f, Off f ∧ f ∘ project c.π = F

variable {c d} in
theorem Has.mono (h : d.Has F) (le : c.π.ker ≤ d.π.ker) : c.Has F := by
  obtain ⟨f, o, rfl⟩ := h
  obtain ⟨q, cont, -, e⟩ := c.exists_hom d le
  exact ⟨_, off_comp cont o, funext fun x => congrArg f (Pt.ext rfl (e _))⟩

theorem exists_has {ε : ℝ} (h : IsOff F) (pos : 0 < ε) (near : ∀ k ∈ c.π.ker, ∀ x, F x ≤ F ⟨x.u, x.sheet * k⟩ + ε) :
    ∃ g, c.Has g ∧ g ≤ F ∧ ∀ x, F x ≤ g x + (ε + ε) := by
  let f (y : Pt c.H) := sInf (F '' {x | project c.π x = y})
  have eq x : f (project c.π x) = sInf ((fun k => F ⟨x.u, x.sheet * k⟩) '' {k | c.π k = 1}) := by
    refine congrArg sInf (Set.ext fun a => ⟨?_, ?_⟩)
    · rintro ⟨y, e, rfl⟩
      have eu : y.u = x.u := (Pt.ext_iff.1 e).1
      have es : c.π y.sheet = c.π x.sheet := (Pt.ext_iff.1 e).2
      exact ⟨x.sheet⁻¹ * y.sheet, by simp [es], by simp [← eu]⟩
    · rintro ⟨k, (e : _ = _), rfl⟩
      exact ⟨⟨x.u, x.sheet * k⟩, Pt.ext rfl (by simp [e]), rfl⟩
  have cont : Continuous f := by
    refine (c.isProperMap.isClosedMap.isQuotientMap c.isProperMap.continuous c.onto).continuous_iff.2 ?_
    simp only [Function.comp_def, eq]
    exact (isClosed_eq c.continuous continuous_const).isCompact.continuous_sInf <| h.continuous.comp <|
      TowerGroup.continuous_mk TowerGroup.continuous_u.fst' (TowerGroup.continuous_sheet.fst'.mul continuous_snd)
  have le x : f (project c.π x) ≤ F x := csInf_le ⟨0, forall_mem_image.2 fun y _ => h.nonneg y⟩ ⟨x, rfl, rfl⟩
  have ge x : F x - ε ≤ f (project c.π x) :=
    by rw [eq]; exact le_csInf ⟨_, 1, map_one c.π, rfl⟩ (forall_mem_image.2 fun k m => sub_le_iff_le_add.2 (near k m x))
  let g y := max (f y - ε) 0
  have below : g ∘ project c.π ≤ F := fun x => max_le (by linarith [le x]) (h.nonneg x)
  refine ⟨_, ⟨g, off_mk (fun _ => le_max_right ..) ((cont.sub continuous_const).max continuous_const) ?_ ?_, rfl⟩, below, fun x => ?_⟩
  · exact (h.hasCompactSupport.image c.isProperMap.continuous).of_isClosed_subset (isClosed_tsupport _) <|
      (c.tsupport_subset g).trans (image_mono (Riesz.tsupport_mono (fun _ => le_max_right ..) below))
  · have := le 1
    rw [map_one, image_eq_zero_of_notMem_tsupport h.one_notMem] at this
    exact ((cont.tendsto 1).eventually_le_const (this.trans_lt pos)).mono fun y k => max_eq_right (sub_nonpos.2 k)
  · have : f (project c.π x) - ε ≤ (g ∘ project c.π) x := le_max_left ..
    linarith [ge x]

variable {ι : Type} {c : ι → LieCover K G P}

structure IsCofinal (c : ι → LieCover K G P) : Prop where
  nonempty : Nonempty ι
  directed : ∀ i j, ∃ k, (c k).π.ker ≤ (c i).π.ker ∧ (c k).π.ker ≤ (c j).π.ker
  separates : ∀ k, (∀ i, (c i).π k = 1) → k = 1

def cone (c : ι → LieCover K G P) : Set (Pt K → ℝ) := {F | ∃ i, (c i).Has F}

theorem IsCofinal.exists_has (h : IsCofinal c) {s : Set (Pt K → ℝ)} (fin : s.Finite) (sub : s ⊆ cone c) :
    ∃ i, ∀ F ∈ s, (c i).Has F := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨h.nonempty.some, nofun⟩
  | insert _ _ ih =>
    obtain ⟨⟨i, hi⟩, rest⟩ := insert_subset_iff.1 sub
    obtain ⟨j, hj⟩ := ih rest
    obtain ⟨k, a, b⟩ := h.directed i j
    exact ⟨k, forall_mem_insert.2 ⟨hi.mono a, fun F m => (hj F m).mono b⟩⟩

theorem IsCofinal.exists_has₂ (h : IsCofinal c) {F F'} (m : F ∈ cone c) (m' : F' ∈ cone c) : ∃ i, (c i).Has F ∧ (c i).Has F' := by
  simpa using h.exists_has (toFinite {F, F'}) (pair_subset m m')

theorem IsCofinal.isDense (h : IsCofinal c) : Riesz.IsDense (cone c) where
  isOff := fun ⟨i, _, o, e⟩ => e ▸ (c i).isOff o
  zero := ⟨h.nonempty.some, 0, off_zero, rfl⟩
  add m m' := by
    obtain ⟨i, ⟨f, o, rfl⟩, g, o', rfl⟩ := h.exists_has₂ m m'
    exact ⟨i, _, off_add o o', rfl⟩
  smul ha := by rintro ⟨i, f, o, rfl⟩; exact ⟨i, _, off_smul o ha, rfl⟩
  dense {F ε} o pos := by
    have := h.nonempty
    obtain ⟨r, hr, near⟩ := Metric.uniformContinuous_iff.1 (o.hasCompactSupport.uniformContinuous_of_continuous o.continuous) _ (half_pos pos)
    obtain ⟨i, sub⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => {k | (c i).π k = 1}) (U := Metric.ball 1 r) h.directed
      (fun i => isClosed_eq (c i).continuous continuous_const) fun k m => by
        rw [h.separates k (mem_iInter.1 m)]; exact Metric.ball_mem_nhds _ hr
    obtain ⟨g, has, le, ge⟩ := (c i).exists_has o (half_pos pos) fun k m x => by
      have e : dist (x.sheet * k) x.sheet = dist k 1 := by simpa using dist_mul_left x.sheet k 1
      have := @near ⟨x.u, x.sheet * k⟩ x (by rw [TowerGroup.dist_eq]; simpa [e] using sub m)
      linarith [(abs_lt.1 this).1]
    exact ⟨g, ⟨i, has⟩, le, by simpa using ge⟩

end LieCover

end FontaineMazurTheory.Local
