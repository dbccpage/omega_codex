import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.BaseEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.ConstantRows

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle.Input
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal Grand.Volume
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P ι : Type} [Fintype ι] [Divisors P] {d N k l l' J : ℕ}
  {X : Summit.Model P d} [Variety.Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T u w t : ℚ} {m : ℝ≥0} {η : ℝ} {𝓓 : Finset ℚ} {D : Input E T m} {Y : Scheme c.R k l}
  {slow : Y.IsSlow c T u w η} {s : Scheme.Size k l l' 𝓓} (B : D.Built slow s) {b : E.β}
set_option maxHeartbeats 800000

theorem Sheet.on_le (S : D.Sheet) (A : Set (Row _ _ ι)) (U q) : S.on b A U q ≤ pi .univ fun _ => D.row S.ω b q := iSup₂_le fun _ _ => inf_le_right

theorem Sheet.based_on (S : D.Sheet) {A : Set (Row _ _ ι)} (fin : A.Finite) {U : Option (Fin S.k) → _} (h : ∀ r, IsBased E.k E.S E.T E.𝓔 (placed .univ) (U r)) :
    IsBased E.k E.S E.T E.𝓔 (placed .univ) (S.on b A U) := by
  unfold on
  induction A, fin using Set.Finite.induction_on with
  | empty => simpa using (h none).map (N' := (ι → D.V ·)) (g := 0) (by simp)
  | insert _ _ k =>
    simp only [iSup_insert]
    exact (((h _).map fun q => mat_comm (J := odd.trans even) ((Set.range_comp even odd).trans_le (Set.image_mono le_top)) _ q).inf_comap (g := fun _ => .id) (fun _ _ _ _ => rfl)
      (((D.based S.ω b).1.mono bot_le).pi ι)).sup k

namespace Built
variable (slow s b) in
abbrev Tend (U : ∀ q, Submodule (E.R q) (ι → D.V q)) (A : Submodule (∀ q, E.R q) (ι → (D.whole slow s b).W)) : Prop :=
  (((D.lattices b).shadow Y.ω).pi ι).IsUltralimitOf U (A.map (((D.ambient b).Γ Y.ω).subtype.compLeft ι))

theorem Tend.add {U W : ∀ q, Submodule (E.R q) (ι → D.V q)} {A C} (h : Tend slow s b U A) (k : Tend slow s b W C) : Tend slow s b (fun q => U q ⊔ W q) (A ⊔ C) :=
  (Shadow.IsUltralimitOf.sup h k).congr (.of_eq (Submodule.map_sup ..))

theorem tend_pi {U : E.β → ∀ q, Submodule (E.R q) (D.V q)} (le : ∀ q, U b q ≤ D.row Y.ω b q) :
    Tend slow s b (fun q => pi .univ fun _ : ι => U b q) (pi .univ fun _ => (D.lim U b).comap ((D.ambient b).Γ Y.ω).subtype) :=
  (((D.lattices b).is_sub (E.T.len_of_le le)).pi ι).congr (.of_eq ((Bridge.map_pi ..).trans (congrArg (fun A => pi .univ fun _ => A)
    ((map_comap_subtype ..).trans (inf_of_le_right (D.lim_mono (W := D.row Y.ω) le))))))

theorem far_map (A : Submodule (∀ q, E.R q) (ι → (D.whole slow s b).W)) :
    (A.map ((B.C b).ι.compLeft ι)).map ((D.lattices b).action.far.compLeft ι) = A.map (((D.ambient b).Γ Y.ω).subtype.compLeft ι) :=
  (map_comp ..).symm.trans (congrArg (map · A) (LinearMap.ext fun _ => funext fun _ => (B.eq b).2.2.2 _))

theorem tend_src (r) : Tend slow s b ((B.C b).U r) (r.elim ⊤ (coeffs (D.whole slow s b))) :=
  ⟨E.T.len_of_le (B.sheet.le b r), (Same.of_eq (B.far_map _).symm).trans ((((B.C b).same.2.2 r).map _).trans (.of_eq (map_comp ..).symm))⟩

theorem tend_on {A : Set (Row c.R (s.K + 1) ι)} (rows : Rows A) (const : AreConst A) {U W} (h : ∀ r, Tend slow s b (U r) (W r)) :
    Tend slow s b (B.sheet.on b (E.terms.row '' A) U) (spansOn _ W flat A t) := by
  refine ⟨E.T.len_of_le (B.sheet.on_le _ _), ?_⟩
  unfold Sheet.on
  simp only [iSup_image, E.T.lim_biSup rows.1, Submodule.map_iSup]
  refine .iSup fun x => .iSup fun m => ?_
  obtain ⟨near, eq⟩ := (D.lattices b).mat_terms E.free.holds (odd.trans even) fun o i => E.terms.term_mem x.deg (x.q o i)
  replace near := near Y.ω
  rw [show x.deg + Y.ω = Y.ω by rw [(const x m).1, zero_add]] at near
  refine .trans (.of_eq ?_) (((((h x.src).same.trans (.of_eq (map_comp ..))).map _).trans (.of_eq (eq _))).trans (((D.lattices b).action.same_limitSubmodule_of_length_eq_zero
    (null_le (h x.src).near near fun q => ((E.T.ℓ q).self_inf ..).trans_le (((E.T.ℓ q).triangle ..).trans (add_le_add ((E.T.ℓ q).map_le ..) le_rfl)))
      (E.T.len_of_le fun _ => inf_le_left)).trans (.of_eq (map_comp ..).symm)))
  refine (map_comp ..).symm.trans (.trans (congrArg (map · _) (LinearMap.ext fun ξ => funext fun o => ?_)) (map_comp ..))
  refine (congrArg Subtype.val (LinearMap.sum_apply ..)).trans ((Submodule.coe_sum ..).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (LinearMap.sum_apply ..).symm))
  exact congrArg ((D.ambient b).act · (ξ i).1) ((congrArg Subtype.val (flat_oddEmbedding (a := t - x.deg) (b := t) ((const x m).2 o i))).trans
    ((move_trans odd even _).symm.trans (congrArg _ (E.terms.limit_term ((rows.2 x m).2 o i)).symm)))

theorem ker_eq : (D.input slow b).map.ker = (D.lim (D.nil Y.ω) b).comap ((D.ambient b).Γ Y.ω).subtype :=
  (comap_map_eq_of_injective (injective_subtype _) _).symm.trans (congrArg _ (D.has_values Y.ω b).choose_spec)

theorem tend_nil : Tend slow s b (fun q => pi .univ fun _ : ι => (B.C b).nil q) (pi .univ fun _ => (D.input slow b).map.ker) := by
  rw [(B.eq b).2.1, ker_eq]; exact tend_pi (D.nil_le _ b)

theorem same_prod {μ} (F : E.Z.Framing (S := (E.F · |>.whole)) E.Q E.f E.clock (E.F · |>.gens) (fractions E.S E.𝓔) E.T 1 μ J) (top : t ≤ μ.τ) {U : ∀ q, Submodule (E.R q) (ι → D.V q)}
    {A C W} (based : IsBased E.k E.S E.T E.𝓔 (placed .univ) U) (le : ∀ q, U q ≤ pi .univ fun _ => D.row Y.ω b q) (h : Tend slow s b U A) (corner : IsCorner _ t μ A C)
    (is : ((((B.C b).lattices E.free E.nested).shadow t).pi ι).IsUltralimitOf W
      (⨆ l, C.map ((((B.C b).lattices E.free E.nested).action.far ∘ₗ E.T.map (fun q => (D.times q).mul (F.v t q.1 l)) ∘ₗ (B.C b).ι).compLeft ι))) :
    Same E.T.G (E.T.lim W) (E.T.lim (E.clock.fst.row E.Q (lattice (S := (E.F · |>.whole)) (E.F · |>.gens) (D.times · |>.pi ι) .univ U) t)) := by
  have L := (B.C b).lattices E.free E.nested
  have spans := (based.isSteady E.F E.slopes (h.finite _) (fun i => ne_top_of_le_ne_top ((ultralimit_sum ..).trans_ne (ENNReal.sum_ne_top.2 fun _ _ => D.each Y.ω b i))
    (ultralimit_mono₂ fun n => ((E.T.ℓ (i, n)).mono (le _) (pi_univ_bot.trans_le bot_le)).trans ((E.T.ℓ (i, n)).pi ..).le)) (D.times · |>.pi ι)
    (fun q ψ => ⟨⟨⟨fun (a : ι → _ →+ D.V q) i => a i ψ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun _ _ _ => rfl).spans
      E.nested E.free.convex E.free.volumes E.free.holds.nonneg E.free.relative.lattices.runs
  have near : E.T.G (A.map ((B.C b).ι.compLeft ι)) (pi .univ fun _ => E.T.lim (D.row Y.ω b)) = 0 := bot_unique ((E.T.G.mono_left ((map_mono (le_top.trans (pi_top .univ).ge)).trans
    (Bridge.map_pi ..).le)).trans ((B.C b).same.1.trans (.of_eq (congrArg E.T.lim (B.eq b).1))).pi.1.le)
  have near' := E.T.cols_pi (D.row Y.ω b) ▸ (E.T.len_cols ..).trans (E.T.len_of_le le)
  have same := ((Same.of_eq (B.far_map A)).trans h.same).trans (.of_eq (map_comp ..))
  replace same : Same E.T.G _ _ := ⟨(((D.lattices b).isEven Y.ω).map_cols near near').symm.trans same.1, (((D.lattices b).isEven Y.ω).map_cols near' near).symm.trans same.2⟩
  have key := corner.same (by
    rw [← E.T.G.map_eq (B.C b).injective, Submodule.map_bot, (B.C b).same.1.eq (.of_eq rfl), E.T.len_bot]; exact (B.C b).steady.1.finite) top ((B.C b).ultralimit_comparison E.free E.nested F) F.eq
    (fun l => L.action.map_limitSubmodule_null_of_length_eq_zero (fun l q => (D.times q).mul (F.v t q.1 l)) same l (spans.near (u := (F.v t · l)) (F.exact t) (F.made t top · l))) (by
      rw [← E.T.G.map_eq (f := (B.C b).ι.compLeft ι) (B.C b).injective.comp_left A, Submodule.map_bot,
        same.eq (.of_eq (Submodule.map_bot E.T.cols).symm), E.T.G.map_eq E.T.cols_injective, E.T.len_bot, ← one_mul (_ ^ _)]
      exact le_trans (L.action.limitSubmodule_bot_le_length _) (spans.size t))
  have other : ((L.shadow t).pi ι).IsUltralimitOf _ _ := ⟨E.T.len_of_le fun q => by
    simpa [LevelIndexing.row, lattice, (B.eq b).1] using (D.times q).prod_le_pi (le q), key.trans (.of_eq (map_comp ..).symm)⟩
  exact ⟨(E.T.len_lim ..).trans ((is.len other).symm.trans (E.T.G.eq_zero le_rfl)), (E.T.len_lim ..).trans ((other.len is).symm.trans (E.T.G.eq_zero le_rfl))⟩

variable {A C : Set (Row c.R (s.K + 1) ι)} (gen : Rows A) (rel : Rows C) (a : AreConst A) (r : AreConst C)
include gen rel a r

theorem isProduct : B.sheet.IsProduct (E.terms.lift ⟨0, A, C⟩) := by
  classical
  have based {A : Set (Row c.R (s.K + 1) ι)} (rows : Rows A) (b) := B.sheet.based_on (b := b) (E.terms.good_row rows).1 fun r => (B.based r b).mono (by unfold placed; gcongr; simp)
  have lower (b) := (based rel b).sup (((B.eq b).2.1 ▸ D.nil_based Y.ω b : IsBased _ _ _ _ _ (B.C b).nil).mono bot_le |>.pi ι)
  refine ⟨fun b => ⟨based gen b, lower b⟩, fun t b => ?_⟩
  obtain ⟨μ, J, eq, top, x, y⟩ := exists_comapScaledLengthModel one_pos ((scaledLengthModels_top t).and (gen.eventually.and rel.eventually))
  obtain ⟨F⟩ := E.free.relative.nonempty_frames E.free.holds E.free.tame μ eq
  have tie := (B.C b).ultralimit_comparison E.free E.nested F
  have span {A : Set (Row c.R (s.K + 1) ι)} (rows : Rows A) (mem : ∀ x ∈ A, x.In μ.𝓡) := ((B.C b).is_span E.free E.nested (E.terms.good_row rows) t).congr
    ((tie.span (M := D.whole slow s b) (M' := ((D.input slow b).present s).side false) (p := (D.input slow b).map) (fun x m => ⟨(rows.2 x m).1, mem x m⟩) top).trans
      (.of_eq (congrArg (Body.span _ · t) (E.terms.limit_row rows).symm)))
  have one := B.rows.same_span E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) (E.terms.good_row gen).1 0 t b
  have two := B.rows.same_bot E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) (F := E.terms.lift ⟨0, A, C⟩) (E.terms.good_row rel).1 t b
  simp only [sub_zero] at one two
  refine ⟨B.same_prod F top (based gen b) (B.sheet.on_le _ _) (B.tend_on gen a B.tend_src) a.spans ((span gen x).of_same one),
    B.same_prod F top (lower b) (fun q => sup_le (B.sheet.on_le ..) (pi_mono fun _ _ => ((B.C b).le q).1.trans (congrFun (B.eq b).1 q).le)) ((B.tend_on rel r B.tend_src).add B.tend_nil)
      (r.spans.sup (corner_pi (B.C b).full)) ((((span rel y).sup (((((B.C b).lattices E.free E.nested).is_sub
        (E.T.len_of_le fun q => (D.times q).prod_mono le_rfl ((B.C b).le q).1)).congr (tie.nil top)).pi ι)).of_same two).congr (.of_eq (sup_frames tie top _)))⟩

theorem len_rest {U : E.β → ∀ q, Submodule (E.R q) (D.V q)} (le : ∀ q, U b q ≤ D.row Y.ω b q) (j) : letI M := E.terms.lift ⟨0, A, C⟩
    E.T.len (B.sheet.upper M b) (fun q => B.sheet.lower M b q ⊔ B.sheet.on b M.gen (fun _ q => pi .univ fun _ => U b q) q) =
      (Formal.mk 0 A C).rest (((D.input slow b).present s).side j) E.T.G ((D.input slow b).down (D.lim U b)) flat 1 :=
  (Shadow.IsUltralimitOf.len (B.tend_on gen a B.tend_src) (((B.tend_on rel r B.tend_src).add B.tend_nil).add (B.tend_on gen a fun _ => tend_pi le))).symm.trans
    ((E.T.G.map_eq (f := ((D.ambient b).Γ Y.ω).subtype.compLeft ι) (injective_subtype _).comp_left ..).trans (rest_onto ((D.input slow b).onto_whole _ j) ⟨0, A, C⟩ _ flat).symm)
end Built
end FormsAsCovers.Summit.Robustness.Middle.Input
