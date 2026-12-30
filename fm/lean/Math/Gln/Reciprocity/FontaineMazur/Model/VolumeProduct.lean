import Gln.Reciprocity.FontaineMazur.Model.DiagonalMatrices

noncomputable section

open NumberField IsDedekindDomain ProfileModel Products RankModule ValuedModule PlaceModule MetricLattice
  Discrete Discrete.PartitionProfile Filter
open Fintype (card)

namespace FontaineMazurTheory.Model

namespace Volume

variable {ι κ : Type} [Fintype ι] [Fintype κ]

section Meet

variable {R : Type} [CommRing R] {M : ValuedModule R} (c : M.Action Symmetry) {A B : M.Sub ι} {S T : M.Sub κ}

theorem meet_inf_meet (A B : M.Sub ι) (S T : M.Sub κ) :
    meet c A S ⊓ meet c B T = meet c (A ⊓ B) (S ⊓ T) := by
  ext x
  simp only [meet, cross, Hom.app_inf, Sub.mem_inf, mem_cols, mem_rows, forall_and]
  exact and_and_and_comm

theorem meet_mono (h : A ≤ B) (h' : S ≤ T) : meet c A S ≤ meet c B T := by
  rw [← inf_eq_left, meet_inf_meet, inf_of_le_left h, inf_of_le_left h']

theorem val_meet_sup_meet (h : A ≤ B) (S T : M.Sub κ) :
    val (meet c A S ⊔ meet c B T) = val (meet c A S) + val (meet c B T) - val (meet c A (S ⊓ T)) := by
  rw [← val_sup_add_val_inf, meet_inf_meet, inf_of_le_left h, add_sub_cancel_right]

theorem Stretches.meet {q : κ → ℕ} (h : Stretches q S T) (A : M.Sub ι) :
    Stretches (fun p => q p.2) (meet c A S) (meet c A T) := fun x hx => by
  simp only [Products.meet, cross, Sub.mem_inf, mem_cols, mem_rows] at hx ⊢
  exact ⟨fun j => nsmul_mem (hx.1 j) (q j), fun i => h.lax (c _).isLax _ (hx.2 i)⟩

end Meet

def exchange : ℕ ↪ ℕ := ⟨fun n => n + 1 - 2 * (n % 2), fun m n h => by dsimp only at h; omega⟩

theorem exchange_indexCopy (a : Fin 2) (n : ℕ) : exchange (indexCopy a n) = indexCopy a.rev n := by
  change 2 * n + a + 1 - 2 * ((2 * n + a) % 2) = 2 * n + a.rev
  rw [Fin.val_rev]
  omega

theorem eventually_exchange (a : Fin 2) (x : PartitionProfile) :
    ∀ᶠ g in relabelFilter exchange, g • x.rotate (Pi.single a 1) = x.rotate (Pi.single a.rev 1) := by
  refine eventually_smul_eq_of_relabel _ fun t ω ω' => ?_
  have onto : ∀ n, n ∈ Set.range (relabelSite exchange) := forall_site.2 fun b n =>
    ⟨siteCopy b.rev n, Prod.ext rfl ((exchange_indexCopy _ _).trans (by rw [Fin.rev_rev]; rfl))⟩
  have eq (b ω) : restrictCopy b (relabel exchange ω) = restrictCopy b.rev ω :=
    funext fun n => symbol_congr ω (exchange_indexCopy b n.2)
  rw [and_iff_left fun _ n h => (h (onto n)).elim, rotate_iff, rotate_iff, Fin.rev_surjective.forall]
  refine forall_congr' fun b => ?_
  have : (Pi.single a.rev 1 : Fin 2 → NNReal) b.rev = (Pi.single a 1 : Fin 2 → NNReal) b := by
    simp only [Pi.single_apply, Fin.rev_inj]
  rw [eq, eq, this]

theorem eventually_move_exchange {K : Type} [Field K] (a : Fin 2) (φ : Formula K ι) :
    ∀ᶠ g in relabelFilter exchange, (φ.move (.copy a)).move (.ofLocalPerm g) = φ.move (.copy a.rev) := by
  induction φ with
  | box p =>
    filter_upwards [eventually_all.2 fun i => eventually_exchange a (p i).1] with g h
    exact congrArg Formula.box (funext fun i => Prod.ext (h i) rfl)
  | directSum _ _ h h' | mapSup _ _ _ h h' | infComap _ _ _ h h' =>
    filter_upwards [h, h'] with g h h'
    simp only [Formula.move, h, h']

variable {K : Type} [Field K] [NumberField K] {X : AdelicModel K} (𝔭 : HeightOneSpectrum (𝓞 K))

local notation "L" => LocalLattices.toIntegralStructure (AdelicModel.lattices X 𝔭)

theorem eventually_app_exchange (a : Fin 2) {S : X.M.Sub ι} (h : S ∈ X.definableSubspaces ι) :
    ∀ᶠ g in relabelFilter exchange,
      (X.action (.ofLocalPerm g)).app ((X.action (.copy a)).app S) = (X.action (.copy a.rev)).app S := by
  obtain ⟨φ, rfl⟩ := Formula.exists_eq h
  filter_upwards [eventually_move_exchange a φ] with g h
  simp only [← Formula.eval_move, h]

theorem volume_exchange (k : ι × κ → ℝ) (A B : X.M.Sub ι) (S T : X.M.Sub κ) :
    volume L k (meet X.action A S ⊔ meet X.action B T) =
      volume L (fun p => k p.swap) (meet X.action S A ⊔ meet X.action T B) := by
  refine (X.isGenerated.dense ι).induction (P := fun A => volume L k (meet X.action A S ⊔ _) =
    volume L _ (meet X.action S A ⊔ _)) (fun A hA => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) A
  refine (X.isGenerated.dense ι).induction (P := fun B => volume L k (_ ⊔ meet X.action B T) =
    volume L _ (_ ⊔ meet X.action T B)) (fun B hB => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) B
  refine (X.isGenerated.dense κ).induction (P := fun S => volume L k (meet X.action A S ⊔ _) =
    volume L _ (meet X.action S A ⊔ _)) (fun S hS => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) S
  refine (X.isGenerated.dense κ).induction (P := fun T => volume L k (_ ⊔ meet X.action B T) =
    volume L _ (_ ⊔ meet X.action T B)) (fun T hT => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) T
  obtain ⟨g, ⟨gA, gB⟩, gS, gT⟩ := (((eventually_app_exchange 0 hA).and (eventually_app_exchange 0 hB)).and
    ((eventually_app_exchange 1 hS).and (eventually_app_exchange 1 hT))).exists
  let e : (Σ _ : Unit, κ × ι) ≃ ι × κ := ⟨fun p => p.2.swap, fun p => ⟨(), p.swap⟩, fun _ => rfl, fun _ => rfl⟩
  have swap (A : X.M.Sub ι) (S : X.M.Sub κ) : cross A S = Sub.pi e fun _ => cross S A := by
    ext x
    simp only [cross, Sub.mem_inf, mem_cols, mem_rows, Sub.mem_pi]
    exact ⟨fun h _ => h.symm, fun h => (h ()).symm⟩
  rw [← volume_app L (X.lattices 𝔭).isEquivariant (.ofLocalPerm g), Hom.app_sup, meet, meet, app_cross,
    app_cross, gA, gB, gS, gT, swap, swap, Sub.pi_sup_pi, volume_pi, Fintype.sum_unique]
  rfl

variable (good : IsGood X) {A' A : X.M.Sub ι} {T' T : X.M.Sub κ}
include good

theorem dim_stair (hA : A' ≤ A) (hT : T' ≤ T) :
    dim (meet X.action A' T ⊔ meet X.action A T') = dim A' * dim T + (dim A - dim A') * dim T' := by
  rw [← val_eq_dim, val_meet_sup_meet _ hA, inf_of_le_right hT]
  simp only [val_eq_dim, good.dims _ _]
  ring

theorem lattice_meet (A : X.M.Sub ι) (T : X.M.Sub κ) (n : ℕ) : (L).lattice (meet X.action A T) n =
    meet (X.lattices 𝔭).placeAction.hom ((L).lattice A n) ((L).lattice T n) := by
  refine eq_of_le_of_val_le ?_ ?_
  · simp only [meet, ← (L).lattice_app (X.lattices 𝔭).isEquivariant]
    exact (((L).isLax_lattice n).monotone.map_inf_le _ _).trans
      (inf_le_inf (((L).isLax_lattice n).map_pi _ _).le (((L).isLax_lattice n).map_pi _ _).le)
  · have := good.lengths 𝔭 A n _ (((L).isRay T).mem_Icc n)
    rw [(L).val_lattice] at this ⊢
    rw [good.dims, Fintype.card_prod, Nat.cast_mul]
    linarith

theorem length_right (hA : A' ≤ A) (hT : T' ≤ T) (d : κ → ℕ) :
    length L (fun p => d p.2) (meet X.action A' T ⊔ meet X.action A T') =
      dim A' * length L d T + (dim A - dim A') * length L d T' := by
  obtain ⟨n, hn⟩ := Finite.exists_le d
  rw [length_eq_relVal L _ hn, length_eq_relVal L _ hn, length_eq_relVal L _ fun p : ι × κ => hn p.2]
  let c := (X.lattices 𝔭).placeAction.hom
  let I := Set.Icc ((X.lattices 𝔭).ball n κ) ((X.lattices 𝔭).ball 0 κ)
  set Z := Sub.box fun j => (X.lattices 𝔭).ball (d j) Unit
  have sup {Y Y'} (h : Y ∈ I) (h' : Y' ∈ I) : Y ⊔ Y' ∈ I := ⟨le_sup_of_le_left h.1, sup_le h.2 h'.2⟩
  have mem (T) : (L).lattice T n ∈ I := ((L).isRay T).mem_Icc n
  have hZ : Z ∈ I := ⟨(ball_eq_box _).le.trans (Sub.box_mono fun j => ball_antitone (mod_cast hn j)),
    (Sub.box_mono fun j => ball_antitone (Nat.cast_nonneg _)).trans (ball_eq_box _).ge⟩
  have mono {ι : Type} [Fintype ι] {A B : X.M.Sub ι} (h : A ≤ B) : (L).lattice A n ≤ (L).lattice B n :=
    ((L).isLax_lattice n).monotone h
  have one (A : X.M.Sub ι) {Y} (h : Y ∈ I) : val (meet c ((L).lattice A n) Y) = _ :=
    eq_sub_of_add_eq (good.lengths 𝔭 A n Y h)
  have two {A' : X.M.Sub ι} (le : A' ≤ A) {Y Y'} (h : Y ∈ I) (h' : Y' ∈ I) :
      val (meet c ((L).lattice A' n) Y ⊔ meet c ((L).lattice A n) Y') =
        dim A' * val (Y ⊔ Y') + (dim A - dim A') * val Y' + n * card κ * (dim A - card ι) := by
    rw [val_meet_sup_meet c (mono le), one _ h, one _ h', one _ ⟨le_inf h.1 h'.1, inf_le_of_left_le h.2⟩]
    linear_combination -dim A' * val_sup_add_val_inf Y Y'
  have stair : meet c ((L).lattice A' n) ((L).lattice T n) ⊔ meet c ((L).lattice A n) ((L).lattice T' n) =
      (L).lattice (meet X.action A' T ⊔ meet X.action A T') n := by
    refine eq_of_le_of_val_le (sup_le ((lattice_meet 𝔭 good ..).ge.trans (mono le_sup_left))
      ((lattice_meet 𝔭 good ..).ge.trans (mono le_sup_right))) ?_
    rw [two hA (mem _) (mem _), sup_of_le_left (mono hT)]
    simp only [(L).val_lattice, dim_stair good hA hT, Fintype.card_prod, Nat.cast_mul]
    linarith
  have distrib : meet c ((L).lattice A n) ((L).lattice T' n) ⊔ meet c ((L).lattice A n) Z =
      meet c ((L).lattice A n) ((L).lattice T' n ⊔ Z) := by
    refine eq_of_le_of_val_le (sup_le (meet_mono c le_rfl le_sup_left) (meet_mono c le_rfl le_sup_right)) ?_
    rw [two le_rfl (mem _) hZ, one _ (sup (mem _) hZ)]
    linarith
  have box : (Sub.box fun p : ι × κ => (X.lattices 𝔭).ball (d p.2) Unit) ⊓
      cols κ ((c (.copy 0)).app ((L).lattice A n)) = meet c ((L).lattice A n) Z := by
    refine (inf_comm ..).trans (congrArg _ (Sub.ext fun x => ?_))
    simp only [Z, c, Reduction.app_box, PlaceModule.Action.app_ball, mem_rows, Sub.mem_box, Prod.forall]
  have inside : meet c ((L).lattice A' n) ((L).lattice T n) ⊔ meet c ((L).lattice A n) ((L).lattice T' n) ≤
      cols κ ((c (.copy 0)).app ((L).lattice A n)) :=
    sup_le ((meet_mono c (mono hA) le_rfl).trans inf_le_left) inf_le_left
  rw [← stair, ← relVal_inf_eq_of_le inside, box]
  simp only [relVal_eq_val_sup_sub]
  rw [sup_assoc, distrib, two hA (mem _) (sup (mem _) hZ), one _ hZ, ← sup_assoc, sup_of_le_left (mono hT)]
  ring

theorem length_left (hA : A' ≤ A) (hT : T' ≤ T) (d : ι → ℕ) :
    length L (fun p => d p.1) (meet X.action A' T ⊔ meet X.action A T') =
      dim T' * length L d A + (dim T - dim T') * length L d A' := by
  rw [← length_right 𝔭 good hT hA, length_eq_neg_volume, length_eq_neg_volume, volume_exchange, sup_comm]
  rfl

theorem length_stair {m e : ℕ} (hm : m ≠ 0) (he : 𝔭.ord (m : K) = e) (hA : A' ≤ A) (hT : T' ≤ T)
    (d : ι → ℕ) (c : κ → ℕ) :
    length L (fun p => d p.1 + c p.2 * e) (meet X.action A' T ⊔ meet X.action A T') =
      dim T' * length L d A + (dim T - dim T') * length L d A' +
        (dim A' * length L (fun j => c j * e) T + (dim A - dim A') * length L (fun j => c j * e) T') := by
  classical
  obtain ⟨n, hn⟩ := Finite.exists_le c
  let t : Matrix κ κ K := .diagonal fun j => (m ^ c j : ℕ)
  have unit : IsUnit t := Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun j => by simp [hm])
  have ord (c : ℕ) : 𝔭.ord ((m ^ c : ℕ) : K) = (c * e : ℕ) := by
    simp [HeightOneSpectrum.ord_pow, he]
  have there (T : X.M.Sub κ) : Stretches (fun j => m ^ c j) (T.comap t) T := fun x hx => by
    rwa [Sub.mem_comap, onTuples_diagonal_natCast] at hx
  have back (T : X.M.Sub κ) : Stretches (fun j => m ^ (n - c j)) T (T.comap t) := fun x hx => by
    rw [Sub.mem_comap, onTuples_diagonal_natCast]
    simp only [smul_smul, ← pow_add, Nat.add_sub_cancel' (hn _)]
    exact nsmul_mem hx (m ^ n)
  have lower := length_sub_length_le X (d := 0) (d' := fun p => d p.1) (fun _ => pow_ne_zero _ hm)
    (fun _ => ord _) (((there T).meet X.action A').sup ((there T').meet X.action A)) fun _ => Nat.zero_le _
  have upper := length_sub_length_le X (d := fun p => (0 : ι × κ → ℕ) p + c p.2 * e)
    (d' := fun p => d p.1 + c p.2 * e) (fun _ => pow_ne_zero _ hm)
    (fun _ => ord _) (((back T).meet X.action A').sup ((back T').meet X.action A)) fun _ => by simp
  simp only [Pi.add_def, add_assoc, ← add_mul, Nat.add_sub_cancel' (hn _), length_add_const] at upper
  simp only [length_zero] at upper lower
  simp only [Pi.add_def, Pi.zero_apply, zero_add] at upper lower
  rw [length_left 𝔭 good hA (Sub.comap_mono t hT), length_right 𝔭 good hA hT fun j => c j * e,
    dim_comap_of_isUnit unit, dim_comap_of_isUnit unit] at upper lower
  linarith

end Volume

open Volume in
theorem abs_volume_stair_le {K ι κ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ]
    {X : AdelicModel K} (good : IsGood X) {m : ℕ} {𝔭} (mem : 𝔭 ∈ primeSupport (m : 𝓞 K))
    (a : ι → ℝ) (b : κ → ℝ) {A' A : X.M.Sub ι} {T' T : X.M.Sub κ} (hA : A' ≤ A) (hT : T' ≤ T) :
    letI L := (X.lattices 𝔭).toIntegralStructure
    |volume L (fun p : ι × κ => a p.1 + b p.2) (meet X.action A' T ⊔ meet X.action A T') -
      ((dim T - dim T') * volume L a A' + dim T' * volume L a A +
        dim A' * volume L b T + (dim A - dim A') * volume L b T')| ≤
      4 * (card ι * card κ) * 𝔭.nnord (m : 𝓞 K) := by
  set L := (X.lattices 𝔭).toIntegralStructure
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (𝔭.ord_algebraMap_nonneg (K := K) (m : 𝓞 K))
  have pos : 0 < e := Nat.pos_of_ne_zero fun h => mem_primeSupport.1 mem (he.trans (by simp [h]))
  have nn : (𝔭.nnord (m : 𝓞 K) : ℝ) = e := (congrArg (Int.cast : ℤ → ℝ) he).trans (Int.cast_natCast e)
  rw [map_natCast] at he
  have hm : m ≠ 0 := by rintro rfl; simp at he; omega
  obtain ⟨C, d, hd⟩ := exists_rounding a pos
  obtain ⟨C', c, hc⟩ := exists_rounding b pos
  have whole := abs_volume_sub_length_le L (a := fun p : ι × κ => a p.1 + b p.2) (C := C + C') (ε := e + e)
    (d := fun p => d p.1 * e + c p.2 * e) (fun p => by
      refine .trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (hd p.1) (hc p.2)))
      rw [Nat.cast_add]; congr 1; ring) (meet X.action A' T ⊔ meet X.action A T')
  rw [length_stair 𝔭 good hm he hA hT (fun i => d i * e), dim_stair good hA hT, Fintype.card_prod,
    Nat.cast_mul, abs_le] at whole
  have scale {x y t : ℝ} (h : |x| ≤ y) (ht : 0 ≤ t) : t * -y ≤ t * x ∧ t * x ≤ t * y :=
    (abs_le.1 h).imp (mul_le_mul_of_nonneg_left · ht) (mul_le_mul_of_nonneg_left · ht)
  have h₁ := scale (abs_volume_sub_length_le L hd A') (sub_nonneg.2 (dim_mono hT))
  have h₂ := scale (abs_volume_sub_length_le L hd A) (dim_nonneg T')
  have h₃ := scale (abs_volume_sub_length_le L hc T) (dim_nonneg A')
  have h₄ := scale (abs_volume_sub_length_le L hc T') (sub_nonneg.2 (dim_mono hA))
  have : dim A * (card κ * e) ≤ card ι * (card κ * e) := by gcongr; exact (dim_mono le_top).trans dim_top.le
  have : dim T * (card ι * e) ≤ card κ * (card ι * e) := by gcongr; exact (dim_mono le_top).trans dim_top.le
  rw [nn, abs_le]
  constructor <;> linarith

theorem abs_volume_product_le {K ι κ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ]
    {X : AdelicModel K} (good : IsGood X) {m : ℕ} {𝔭} (mem : 𝔭 ∈ primeSupport (m : 𝓞 K))
    (a : ι → ℝ) (b : κ → ℝ) {A' A : X.M.Sub ι} (le : A' ≤ A) (T : X.M.Sub κ) :
    letI L := (X.lattices 𝔭).toIntegralStructure
    |volume L (fun p : ι × κ => a p.1 + b p.2) (meet X.action A' ⊤ ⊔ meet X.action A T) -
      ((Fintype.card κ - dim T) * volume L a A' + dim T * volume L a A +
        dim A' * ∑ j, b j + (dim A - dim A') * volume L b T)| ≤
      10 * (Fintype.card ι * Fintype.card κ) * 𝔭.nnord (m : 𝓞 K) := by
  have := abs_volume_stair_le good mem a b le (le_top (a := T))
  rw [dim_top, volume_top] at this
  exact this.trans (by gcongr; norm_num)

end FontaineMazurTheory.Model
