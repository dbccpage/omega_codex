import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.OperatorMatrixRank
noncomputable section
namespace SteinbergRankThree.Isogeny.World
open GaussianFoundations GaussianFoundations.Laurent Function AddMonoidAlgebra
variable {R S A : Type} [Ring R] [Ring S] [Ring A] {ι κ α β γ δ : Type} {m : ℕ}

abbrev Slot := ((Fin 3 ⊕ Fin 3) ⊕ Fin 2 × Fin 2) ⊕ Fin 2 × Fin 2

section
variable {R S A : Type}

def coeffs (x : Slot → R) : Coeffs R :=
  ⟨fun j => x (.inl (.inl (.inl j))), fun j => x (.inl (.inl (.inr j))), .of fun a b => x (.inl (.inr (a, b))), .of fun a b => x (.inr (a, b))⟩

theorem coeffs_surjective : Surjective (coeffs (R := R)) := fun u => ⟨Sum.elim (Sum.elim (Sum.elim u.η u.η') u.x.uncurry) u.y.uncurry, rfl⟩

@[simp] theorem map_coeffs (x : Slot → R) (f : R → S) : (coeffs x).map f = coeffs fun v => f (x v) := rfl

@[simp] theorem entries_coeffs (x : Slot → R) : (coeffs x).entries = .range x := by
  rw [Sum.range_eq x, Sum.range_eq (x ∘ _), Sum.range_eq ((x ∘ _) ∘ _)]; rfl

@[simp] theorem entries_map (u : Coeffs R) (f : R → S) : (u.map f).entries = f '' u.entries := by
  obtain ⟨x, rfl⟩ := coeffs_surjective u; rw [map_coeffs, entries_coeffs, entries_coeffs]; exact Set.range_comp ..

theorem coeffs_map_map (u : Coeffs R) (f : R → S) (g : S → A) : (u.map f).map g = u.map fun a => g (f a) := rfl

end

def polyMap (f : R →+* S) : Poly R ι →+* Poly S ι := mapRingHom _ f

@[simp] theorem coeff_polyMap (f : R →+* S) (P : Poly R ι) (x) : (polyMap f P).coeff x = f (P.coeff x) := by simp [polyMap]

@[simp] theorem polyMap_single (f : R →+* S) (x : ι →₀ ℕ) (a) : polyMap f (single x a) = single x (f a) := by simp [polyMap]

theorem map_generic (F : Poly R ι →+* Poly S κ) {f : R → S} {j k} (h : ∀ a, F (single 0 a) = single 0 (f a))
    (v : F (single (.single j 1) 1) = single (.single k 1) 1) (u : Coeffs R) (b) : (u.generic j b).map F = (u.map f).generic k b := by
  cases b <;> simp only [Coeffs.generic, Bool.cond_false, Bool.cond_true, Coeffs.source, Coeffs.target, Pt.map, Coeffs.map, comp_apply, Matrix.map_apply,
    _root_.map_add, _root_.map_mul, map_pow, _root_.map_one, h, v]

theorem generic_map (f : R →+* S) (u : Coeffs R) (j : ι) (b) : (u.map f).generic j b = (u.generic j b).map (polyMap f) :=
  (map_generic _ (by simp) (by simp) u b).symm

theorem map_segre (f : R →+* S) (P Q : Pt R) (i a b) : f (P.segre (Q.turn i) a b) = (P.map f).segre ((Q.map f).turn (f i)) a b := by
  fin_cases a <;> fin_cases b <;> simp [Pt.segre]

theorem pencils_map (f : R →+* S) (i) (u : ι → Coeffs R) (p : Fin m → Pencil ι) : (pencils i u p).map (polyMap f) = pencils (f i) (fun j => (u j).map f) p := by
  ext r c : 1
  show polyMap f (pencils i u p r c) = _
  simp only [pencils, map_list_prod, List.map_ofFn, comp_def, map_segre, generic_map, polyMap_single, map_pow]

def minor (M : Matrix α β (Poly R ι)) (r : γ → α × (ι →₀ ℕ)) (c : δ → β × (ι →₀ ℕ)) : Matrix γ δ R :=
  .of fun x y => (M (r x).1 (c y).1 * single (c y).2 1).coeff (r x).2

theorem minor_map (f : R →+* S) (i) (u : ι → Coeffs R) (p : Fin m → Pencil ι) (r : γ → _) (c : δ → _) :
    (minor (pencils i u p) r c).map f = minor (pencils (f i) (fun j => (u j).map f) p) r c := by
  ext; simp only [minor, ← pencils_map, Matrix.map_apply, Matrix.of_apply, ← coeff_polyMap, _root_.map_mul, polyMap_single, _root_.map_one]

structure AreCommuting (t i : R) (u : ι → Coeffs R) : Prop where
  isIsogeny (j) : (u j).IsIsogeny t
  commute : Pairwise fun j k => ∀ a ∈ (u j).entries, ∀ b ∈ (u k).entries, Commute a b
  sq : i ^ 2 = -1
  central (j) : ∀ a ∈ (u j).entries, Commute t a ∧ Commute i a

theorem isIsogeny_map (f : R →+* S) (u : Coeffs R) (t) : (u.map f).IsIsogeny (f t) ↔ f.mapMatrix (u.x * u.y) = f.mapMatrix 1 ∧ f.mapMatrix (u.y * u.x) = f.mapMatrix 1 ∧
    (∀ c c', ∀ a ∈ (u.generic () c).coords, ∀ b ∈ (u.generic () c').coords, polyMap f (a * b) = polyMap f (b * a)) ∧
    ∀ c, let P := u.generic () c; polyMap f (P.η ^ 2) = polyMap f (P.x₀ ^ 4 - 2 * (bif c then 0 else single 0 t) * P.x₀ ^ 2 * P.x₁ ^ 2 + P.x₁ ^ 4) := by
  have (P : Pt (Poly R Unit)) : (P.map (polyMap f)).coords = polyMap f '' P.coords := by simp [Pt.coords, Set.image_insert_eq]
  refine Iff.trans ⟨fun h => And.intro h.1 (And.intro h.2 (And.intro h.3 (And.intro h.4 h.5))), fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩ ?_
  simp only [generic_map, this, Set.forall_mem_image, Bool.forall_bool, Bool.cond_false, Bool.cond_true, _root_.map_add, _root_.map_sub, _root_.map_mul, map_pow,
    _root_.map_one, map_ofNat, _root_.map_zero, polyMap_single]
  rfl

theorem AreCommuting.of_forall {K : Type} {R : K → Type} [∀ k, Ring (R k)] (f : ∀ k, A →+* R k) (g : A →+* S) (e : ∀ a b, (∀ k, f k a = f k b) → g a = g b)
    {t i} {u : ι → Coeffs A} (h : ∀ k, AreCommuting (f k t) (f k i) fun j => (u j).map (f k)) : AreCommuting (g t) (g i) fun j => (u j).map g := by
  have comm {a b} (h : ∀ k, Commute (f k a) (f k b)) : Commute (g a) (g b) := by simp only [commute_iff_eq, ← _root_.map_mul] at h ⊢; exact e _ _ h
  have mat {M N : Matrix (Fin 2) (Fin 2) A} (h : ∀ k, (f k).mapMatrix M = (f k).mapMatrix N) : g.mapMatrix M = g.mapMatrix N :=
    Matrix.ext fun a b => e _ _ fun k => congr($(h k) a b)
  have poly {P Q : Poly A Unit} (h : ∀ k, polyMap (f k) P = polyMap (f k) Q) : polyMap g P = polyMap g Q := by
    ext x; simp only [coeff_polyMap]; exact e _ _ fun k => by simp only [← coeff_polyMap, h]
  have mem {j a} (m : a ∈ (u j).entries) k : f k a ∈ ((u j).map (f k)).entries := entries_map .. ▸ ⟨a, m, rfl⟩
  refine ⟨fun j => ?_, fun j j' n => ?_, ?_, fun j => ?_⟩
  · have h k := (isIsogeny_map ..).1 ((h k).isIsogeny j)
    exact (isIsogeny_map ..).2 ⟨mat fun k => (h k).1, mat fun k => (h k).2.1, fun c c' a x b y => poly fun k => (h k).2.2.1 c c' a x b y, fun c => poly fun k => (h k).2.2.2 c⟩
  · simp only [entries_map, Set.forall_mem_image]; exact fun a x b y => comm fun k => (h k).commute n _ (mem x k) _ (mem y k)
  · rw [← map_pow, e (i ^ 2) (-1) fun k => by simpa using (h k).sq]; simp
  · simp only [entries_map, Set.forall_mem_image]
    exact fun a x => ⟨comm fun k => ((h k).central j _ (mem x k)).1, comm fun k => ((h k).central j _ (mem x k)).2⟩

variable {L L' : Lin} [Ranked L] [Ranked L'] [Fintype ι] [DecidableEq ι] [Fintype α]

theorem _root_.SteinbergRankThree.Isogeny.AreCopies.areCommuting {t i : Op L} {u : ι → _} (h : AreCopies t i u) : AreCommuting t i u := ⟨h.1, h.2, h.3, h.4⟩

omit [Fintype ι] in
theorem matrixRank_minor_le_polyRank [Fintype γ] (M : Matrix α α (Poly (Op L) ι)) {a} (r : γ → _) {c : γ → _} (h : ∀ y, (c y).2 ≤ a) : marking₂ (minor M r c) ≤ polyRank M a := by
  refine le_ciSup_of_le ⟨Nat.card (α × Finset.Iic a), Set.forall_mem_range.2 fun s => ?_⟩ (Finset.univ.image fun x => (r x).2) ?_
  · exact (congrArg rk (opImage_eq _)).trans_le (matrixRank_le_card _)
  · exact le_of_le_of_eq (matrixRank_submatrix_le (minor M (fun p : α × Finset.univ.image fun x => (r x).2 => (p.1, p.2.1)) fun q : α × Finset.Iic a => (q.1, q.2.1))
      (fun x => ((r x).1, ⟨(r x).2, by simp⟩)) fun y => ((c y).1, ⟨(c y).2, by simp [h]⟩)) (congrArg rk (opImage_eq _).symm)

omit [Fintype ι] in
theorem polyRank_le [Nonempty α] {M : Matrix α α (Poly (Op L) ι)} {a b}
    (h : ∀ (n) (r c : Fin (n + 1) → _), (∀ y, (c y).2 ≤ a) → marking₂ (minor M r c) ≤ b) : polyRank M a ≤ b := ciSup_le fun s => by
  let T := (α × s) ⊕ α × Finset.Iic a
  let e := Fintype.equivFin T
  let z : α × (ι →₀ ℕ) := (Classical.arbitrary α, 0)
  refine le_trans ?_ (h (Fintype.card T) (Fin.cons z (Sum.elim (fun p => (p.1, p.2.1)) (fun _ => z) ∘ e.symm))
    (Fin.cons z (Sum.elim (fun _ => z) (fun p => (p.1, p.2.1)) ∘ e.symm)) (Fin.cases (by simp [z]) (e.surjective.forall.2 (by simp [T, z]))))
  refine le_of_eq_of_le ?_ (matrixRank_submatrix_le _ (fun x => (e (.inl x)).succ) fun x => (e (.inr x)).succ)
  rw [marking₂, ← opImage_eq]; congr 2; funext _ _; simp [minor, -coeff_mul_single_apply]

theorem areCopies_of_forall {K : Type} {M : K → Lin} [∀ k, Ranked (M k)] (f : ∀ k, A →+* Op (M k)) (g : A →+* Op L)
    (e : ∀ {α : Type} [Fintype α] (M : Matrix α α A) b, (∀ k, marking₂ (M.map (f k)) ≤ b) → marking₂ (M.map g) ≤ b) {t i} {u : ι → Coeffs A}
    (h : ∀ k, AreCopies (f k t) (f k i) fun j => (u j).map (f k)) : AreCopies (g t) (g i) fun j => (u j).map g := by
  have c := AreCommuting.of_forall f g (fun a b h => sub_eq_zero.1 (by
    simpa using congr($(matrixRank_nonpos_iff_eq_zero.1 (e (.of fun _ _ : Unit => a - b) 0 fun k => matrixRank_nonpos_iff_eq_zero.2 (by ext : 1; simp [h]))) () ()))) fun k => (h k).areCommuting
  refine ⟨c.1, c.2, c.3, c.4, fun p a => polyRank_le fun n r c l => ?_⟩
  rw [← minor_map]; refine e _ _ fun k => ?_
  rw [minor_map]; exact (matrixRank_minor_le_polyRank _ _ l).trans ((h k).rank_le ..)

theorem areCopies_map (φ : Emb L L') {t i : Op L} {u : ι → Coeffs (Op L)} :
    (AreCopies (Op.mapHom φ.toHom t) (Op.mapHom φ.toHom i) fun j => (u j).map (Op.mapHom φ.toHom)) ↔ AreCopies t i u :=
  ⟨fun h => areCopies_of_forall (fun _ : Unit => Op.mapHom φ.toHom) (.id _) (by simp [matrixRank_map]) fun _ => h,
    fun h => areCopies_of_forall (fun _ : Unit => .id _) _ (by simp [matrixRank_map]) fun _ => h⟩

end SteinbergRankThree.Isogeny.World
