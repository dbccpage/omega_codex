import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.CupProduct

noncomputable section
namespace RamanujanBound.Variety.Map.Bil
open Function Shift TensorProduct Finset
variable {k : Type} [Field k] {X Y Z : Variety k} {f : Map Z X} {g : Map Z Y} [f.Linear] [g.Linear] {M N N' P P' : Type}
  [AddCommGroup M] [Module X.A M] [Module k M] [IsScalarTower k X.A M]
  [AddCommGroup N] [Module Y.A N] [Module k N] [IsScalarTower k Y.A N] [AddCommGroup N'] [Module Y.A N'] [Module k N'] [IsScalarTower k Y.A N']
  [AddCommGroup P] [Module Z.A P] [AddCommGroup P'] [Module Z.A P'] {n : ℕ}

theorem balanced (μ : Bil f g M N P) (c : k) (m : M) (x : N) : μ (c • m) x = μ m (c • x) := by
  rw [← algebraMap_smul X.A c m, ← algebraMap_smul Y.A c x, map_smulₛₗ, map_smulₛₗ, Linear.commutes, Linear.commutes]; rfl

def tens (μ : Bil f g M N P) : M ⊗[k] N →ₛₗ[f.ring] P where
  __ := liftAddHom (R := k) (LinearMap.toAddMonoidHom'.comp μ.toAddMonoidHom) μ.balanced
  map_smul' a x := by
    dsimp
    induction x with
    | tmul m x => exact μ.map_smulₛₗ₂ a m x
    | add x y h h' => simp only [smul_add, map_add, h, h']

@[simp] theorem tens_tmul (μ : Bil f g M N P) (m : M) (x : N) : μ.tens (m ⊗ₜ x) = μ m x := rfl

variable (M) in
abbrev lT (v : N →ₗ[Y.A] N') : M ⊗[k] N →ₗ[k] M ⊗[k] N' := (v.restrictScalars k).lTensor M

theorem tens_natural (μ : Bil f g M N P) (μ' : Bil f g M N' P') (v : N →ₗ[Y.A] N') (w : P →ₗ[Z.A] P') (h : ∀ m x, μ' m (v x) = w (μ m x))
    (x : M ⊗[k] N) : μ'.tens (lT M v x) = w (μ.tens x) := by
  induction x <;> simp [*]

variable {μ : Bil f g M N P}

theorem bijective_flip : Bijective (tens μ.flip) ↔ Bijective μ.tens := by
  rw [← Bijective.of_comp_iff _ (TensorProduct.comm k M N).bijective]
  refine iff_of_eq (congrArg _ (funext fun x => ?_))
  induction x <;> simp_all

theorem bijective_away (h : Bijective μ.tens) (b : Y.A) : Bijective (tens ((awayMap (a := b) rfl).comp μ)) := by
  let e : Away (N ⊗[k] M) b ≃ₗ[Y.A] Away N b ⊗[k] M :=
    IsLocalizedModule.linearEquiv (.powers b) (toAway _ b) (AlgebraTensorModule.rTensor k M (toAway N b))
  have : (tens ((awayMap (a := b) rfl).comp μ).flip).comp e.toLinearMap = awayMap rfl (tens μ.flip) := away_ext rfl fun x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, IsLocalizedModule.linearEquiv_apply, awayMap_toAway]
    induction x <;> simp_all
  rw [← bijective_flip, ← Bijective.of_comp_iff _ e.bijective]
  have h := awayMap_bijective (a := b) rfl (bijective_flip.2 h)
  rwa [← this] at h

theorem bijective_pi {r : ℕ} {L Q : Fin r → Type} [∀ j, AddCommGroup (L j)] [∀ j, Module Y.A (L j)] [∀ j, Module k (L j)]
    [∀ j, IsScalarTower k Y.A (L j)] [∀ j, AddCommGroup (Q j)] [∀ j, Module Z.A (Q j)] {μ : Bil f g M (∀ j, L j) P} (e : P ≃ₗ[Z.A] ∀ j, Q j)
    {ν : ∀ j, Bil f g M (L j) (Q j)} (b : ∀ j, Bijective (ν j).tens) (h : ∀ m x j, e (μ m x) j = ν j m (x j)) : Bijective μ.tens := by
  rw [← e.bijective.of_comp_iff']
  convert (Bijective.piMap b).comp (piRight k k M L).bijective using 1
  ext x j
  dsimp only [Function.comp_apply, Pi.map_apply]
  induction x with
  | tmul m x => simp [h]
  | add x y h h' => simp only [map_add, Pi.add_apply, h, h']

theorem bijective_hull (h : Bijective μ.tens) : Bijective μ.hull.tens :=
  bijective_pi (.refl _ _) (fun j => bijective_away h (gen Y j)) fun _ _ _ => rfl

theorem bijective_coker {N'' P'' : Type} [AddCommGroup N''] [Module Y.A N''] [Module k N''] [IsScalarTower k Y.A N''] [AddCommGroup P'']
    [Module Z.A P''] {μ' : Bil f g M N' P'} (h : Bijective μ.tens) (h' : Bijective μ'.tens) (μ'' : Bil f g M N'' P'') {p : N →ₗ[Y.A] N'}
    {p' : N' →ₗ[Y.A] N''} {q : P →ₗ[Z.A] P'} {q' : P' →ₗ[Z.A] P''} (E : Exact p p') (F : Exact q q') (s : Surjective p') (t : Surjective q')
    (c : ∀ m x, μ' m (p x) = q (μ m x)) (c' : ∀ m x, μ'' m (p' x) = q' (μ' m x)) : Bijective μ''.tens := by
  have nat := tens_natural μ' μ'' p' q' c'
  refine ⟨(injective_iff_map_eq_zero _).2 fun x z => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective M (g := p'.restrictScalars k) s x
    obtain ⟨y, e⟩ := (F _).1 ((nat x).symm.trans z)
    obtain ⟨y, rfl⟩ := h.2 y
    exact (Module.Flat.lTensor_exact M (f := p.restrictScalars k) (g := p'.restrictScalars k) E x).2
      ⟨y, h'.1 ((tens_natural μ μ' p q c y).trans e)⟩
  · obtain ⟨x, rfl⟩ := t.comp h'.2 y
    exact ⟨_, nat x⟩

theorem bijective_next (h : Bijective μ.tens) : Bijective μ.next.tens := by
  have e := LinearMap.exact_map_mkQ_range (toHull N (gen Y))
  exact bijective_coker h (bijective_hull h) μ.next e (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _)
    μ.hull_toHull μ.next_toNext

variable (f g) in
def Charts : Prop := ∀ a ∈ X.irr, ∀ b ∈ Y.irr, f.ring a * g.ring b ∈ Z.irr.radical

theorem bijective_cup_chart (C : Charts f g) (h : Bijective μ.tens) {b : Y.A} (hb : b ∈ Y.irr) (hN : Bijective fun x : N => b • x)
    (hP : Bijective fun p : P => g.ring b • p) : Bijective (cup μ (add_zero n)).tens := by
  have t : f.Tight P := f.tight_of_unit hP fun Q _ n le => Ideal.map_le_iff_le_comap.2 fun a ha =>
    (Q.2.mem_or_mem (Q.2.radical_le_iff.2 le (C a ha b hb))).resolve_right n
  let e := (LinearEquiv.ofBijective _ (toH_bijective_of_chart (Ideal.le_radical hb) hN)).restrictScalars k
  rw [← Bijective.of_comp_iff _ (e.lTensor (X.H n M)).bijective]
  convert (t.bijective _ h n).comp (X.tensorH M n k N).bijective using 1
  ext x
  dsimp only [Function.comp_apply]
  induction x with
  | add x y h h' => simp only [map_add, h, h']
  | tmul c x =>
    rw [tensorH_apply, toTensorH_tmul, f.mapH_natural (μ.flip x) _ _ .id fun _ => rfl, mapH_id]
    exact cup_toH μ c x

theorem bijective_cup_hull (C : Charts f g) (h : Bijective μ.tens) : Bijective (cup μ.hull (add_zero n)).tens := by
  let e := Y.piH 0 fun j => Away N (gen Y j)
  have := bijective_pi (μ := (cup μ.hull (add_zero n)).compl₂ e.symm.toLinearMap) (Z.piH n _)
    (fun j => bijective_cup_chart (n := n) C (bijective_away h (gen Y j)) (gen_mem j) (smul_bijective_away N _) (smul_bijective_away P _))
    fun c x j => by
      obtain ⟨x, rfl⟩ := e.surjective x
      have := cup_natural μ.hull ((awayMap (a := gen Y j) rfl).comp μ) .id (.proj j) (.proj j) (fun _ _ => rfl) (add_zero n) c x
      rw [mapH_id] at this
      rw [LinearMap.compl₂_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
      exact this.symm
  rw [← Bijective.of_comp_iff _ ((e.symm.restrictScalars k).lTensor (X.H n M)).bijective]
  convert this using 1
  exact funext (tens_natural _ _ e.symm.toLinearMap .id fun _ _ => rfl)

variable (X Y M N) in
abbrev Pairs := ∀ i j : ℕ, X.H i M ⊗[k] Y.H j N

def term (μ : Bil f g M N P) (n i j : ℕ) : X.H i M ⊗[k] Y.H j N →ₛₗ[f.ring] Z.H n P := if e : i + j = n then (cup μ e).tens else 0

def total (μ : Bil f g M N P) (n : ℕ) : Pairs X Y M N →+ Z.H n P :=
  .mk' (fun x => ∑ p ∈ antidiagonal n, μ.term n p.1 p.2 (x p.1 p.2)) fun _ _ => by simp [sum_add_distrib]

section
omit [Module k M] [IsScalarTower k X.A M] [Module k N] [IsScalarTower k Y.A N] [Module k N'] [IsScalarTower k Y.A N']

theorem total_apply (x) : μ.total n x = ∑ p ∈ antidiagonal n, μ.term n p.1 p.2 (x p.1 p.2) := rfl
theorem term_eq {i j : ℕ} (e : i + j = n) : μ.term n i j = (cup μ e).tens := dite_eq_left e

theorem total_map {μ' : Bil f g M N' P'} {v : N →ₗ[Y.A] N'} {w : P →ₗ[Z.A] P'} (h : ∀ m x, μ' m (v x) = w (μ m x)) (x : Pairs X Y M N)
    (y : Pairs X Y M N') (e : ∀ i j, i + j = n → lT _ (Y.mapH j v) (x i j) = y i j) : μ'.total n y = Z.mapH n w (μ.total n x) := by
  rw [total_apply, total_apply, map_sum]
  refine sum_congr rfl fun p hp => ?_
  replace hp : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.1 hp
  rw [term_eq hp, term_eq hp, ← e _ _ hp]
  exact tens_natural _ _ _ _ (fun c d => by simpa using cup_natural μ μ' .id v w h hp c d) _

theorem total_δ (x : Pairs X Y M N) (y : Pairs X Y M (Next N (gen Y))) (z : x (n + 1) 0 = 0)
    (e : ∀ i j, i + j = n → lT _ (((covers Y).exact N).δ j) (y i j) = x i (j + 1)) :
    μ.total (n + 1) x = (((covers Y).map g).exact P).δ n (μ.next.total n y) := by
  rw [total_apply, total_apply, map_sum, Nat.sum_antidiagonal_succ', z, map_zero, zero_add]
  refine sum_congr rfl fun p hp => ?_
  replace hp : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.1 hp
  rw [term_eq hp, term_eq (show p.1 + (p.2 + 1) = n + 1 by omega), ← e _ _ hp]
  exact tens_natural _ _ _ _ (cup_δ μ _ _ μ.hull μ.next μ.hull_toHull μ.next_toNext hp) _

theorem total_hull (x) : μ.hull.total n x = (cup μ.hull (add_zero n)).tens (x n 0) := by
  rw [total_apply, sum_eq_single_of_mem (n, 0) (by simp), term_eq]
  rintro ⟨i, _ | j⟩ e ne
  · simp_all
  · have := subsingleton_of_forall_eq 0 (H_hull (X := Y) (M := N) (i := j))
    rw [Subsingleton.elim (x i (j + 1)) 0, map_zero]
end

variable (μ n) in
def Inj : Prop := ∀ x, μ.total n x = 0 → ∀ i j, i + j = n → x i j = 0

variable (C : Charts f g) (h : Bijective μ.tens)
include C h

theorem inj_hull : μ.hull.Inj n := by
  rintro x z i (_ | j) rfl
  · exact (bijective_cup_hull C h).1 ((total_hull x).symm.trans (z.trans (map_zero _).symm))
  · have := subsingleton_of_forall_eq 0 (H_hull (X := Y) (M := N) (i := j))
    exact Subsingleton.elim ..

theorem surj_hull : Surjective (μ.hull.total n) := fun z => by
  obtain ⟨x, rfl⟩ := (bijective_cup_hull C h).2 z
  exact ⟨Pi.single n (Pi.single 0 x), by simp [total_hull]⟩

theorem mapH_toHull_eq_zero_of_total_eq_zero {x} (z : μ.total n x = 0) : ∀ i j, i + j = n → lT _ (Y.mapH j (toHull N (gen Y))) (x i j) = 0 :=
  inj_hull C h _ (by rw [total_map μ.hull_toHull x _ fun _ _ _ => rfl, z, map_zero])

theorem edge_eq_zero {x} (z : μ.total n x = 0) : x n 0 = 0 :=
  Module.Flat.lTensor_preserves_injective_linearMap ((Y.mapH 0 (toHull N (gen Y))).restrictScalars k) ((covers Y).exact N).injective
    ((mapH_toHull_eq_zero_of_total_eq_zero C h z n 0 rfl).trans (map_zero _).symm)

theorem inj_zero : μ.Inj 0 := fun x z i j e => by
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 e
  exact edge_eq_zero C h z

theorem inj_succ (ih : μ.next.Inj n) : μ.Inj (n + 1) := fun x z => by
  have E := (covers Y).exact N
  have F := ((covers Y).map g).exact P
  choose! y hy using fun i j e => (Module.Flat.lTensor_exact (X.H i M) (f := (E.δ j).restrictScalars k)
    (g := (Y.mapH _ (toHull N (gen Y))).restrictScalars k) (E.exact₁ j) _).1 (mapH_toHull_eq_zero_of_total_eq_zero C h z i (j + 1) (congrArg (· + 1) (e : i + j = n)))
  obtain ⟨c, hc⟩ := (F.exact₃ n _).1 ((total_δ x y (edge_eq_zero C h z) hy).symm.trans z)
  obtain ⟨w, rfl⟩ := surj_hull C h c
  have := ih (y - fun i j => lT _ (Y.mapH j (toNext N (gen Y))) (w i j))
    (by rw [map_sub, total_map μ.next_toNext w (fun i j => lT _ (Y.mapH j (toNext N (gen Y))) (w i j)) fun _ _ _ => rfl, hc, sub_self])
  rintro i (_ | j) e
  · obtain rfl : i = n + 1 := e
    exact edge_eq_zero C h z
  · rw [← hy i j (by omega)]
    exact (Module.Flat.lTensor_exact (X.H i M) (g := (E.δ j).restrictScalars k) (f := (Y.mapH j (toNext N (gen Y))).restrictScalars k)
      (E.exact₃ j) _).2 ⟨w i j, (sub_eq_zero.1 (this i j (by omega))).symm⟩

theorem total_inj (n : ℕ) : μ.Inj n := by
  induction n generalizing N P with
  | zero => exact inj_zero C h
  | succ n ih => exact inj_succ C h (ih (bijective_next h))

theorem exists_total (z : Z.H n P) : ∃ x, Z.mapH n (toHull P fun j => g.ring (gen Y j)) (z - μ.total n x) = 0 := by
  obtain ⟨w, hw⟩ := surj_hull C h (Z.mapH n (toHull P _) z)
  have := total_inj C (bijective_next h) n (fun i j => lT _ (Y.mapH j (toNext N (gen Y))) (w i j))
    (by rw [total_map μ.next_toNext w _ fun _ _ _ => rfl, hw, ((((covers Y).map g).exact P).exact₂ n).apply_apply_eq_zero])
  choose! x hx using fun i j e => (Module.Flat.lTensor_exact (X.H i M) (f := (Y.mapH j (toHull N (gen Y))).restrictScalars k)
    (g := (Y.mapH j (toNext N (gen Y))).restrictScalars k) (((covers Y).exact N).exact₂ j) _).1 (this i j e)
  exact ⟨x, by rw [map_sub, ← total_map μ.hull_toHull x w hx, hw, sub_self]⟩

theorem total_surj (n : ℕ) : Surjective (μ.total n) := by
  induction n generalizing N P with
  | zero => exact fun z => (exists_total C h z).imp fun x e =>
      (sub_eq_zero.1 ((((covers Y).map g).exact P).injective (e.trans (map_zero _).symm))).symm
  | succ n ih =>
    intro z
    obtain ⟨x, e⟩ := exists_total C h z
    obtain ⟨c, e⟩ := ((((covers Y).map g).exact P).exact₁ n _).1 e
    obtain ⟨y, rfl⟩ := ih (bijective_next h) c
    let x' : Pairs X Y M N := fun i j => match j with | 0 => 0 | j + 1 => lT _ (((covers Y).exact N).δ j) (y i j)
    exact ⟨x' + x, by rw [map_add, total_δ x' y rfl fun _ _ _ => rfl, e, sub_add_cancel]⟩

end RamanujanBound.Variety.Map.Bil
