import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.FunctionalProperties
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.TowersOnFactors
import Gln.GaussianModel.SteinbergForms.Lifting.Sections.Main

noncomputable section

namespace SteinbergForms.Lifting.Scheme
open CategoryTheory Limits RamanujanBound Finset Degrees Nets Function

section
variable (n q : ℕ) [NeZero n] [NeZero q]

def standard : ((Fin 2 → ℕ) → ℝ) →ₗ[ℝ] ℝ := sides n q (exists_sections n q).choose (exists_sections n q).choose_spec.choose_spec.choose false

def width : ℕ := (exists_sections n q).choose + n

theorem standard_mem : standard n q ∈ within _ (width n q) := add_mem (sum_mem fun a m => Submodule.smul_mem _ _ fun _ h =>
  h a (mem_window.2 fun k => le_add_right (mem_window.1 m k))) (zero_mem _)

theorem beta_mem : beta n q ∈ within _ (width n q) := sum_mem fun _ _ => sum_mem fun a p => sum_mem fun b q => Submodule.smul_mem _ _ fun _ h =>
  h ![a, b] (mem_window.2 (Fin.forall_fin_two.2 ⟨le_add_left (mem_range.1 p).le, le_add_left (mem_range.1 q).le⟩))

end

variable {ι ι₁ ι₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (n : ℕ) [NeZero n] (q : ι → ℕ)
  [∀ i, NeZero (q i)]

def totalSides : Sides ι (ι × Fin 2) := fun p => piForm (fun i => width n (q i)) fun i => standard n (q i) + if p i then beta n (q i) else 0

def betaSides : Sides ι (ι × Fin 2) := fun p => if ∀ i, p i then piForm (fun i => width n (q i)) fun i => beta n (q i) else 0

theorem betaSides_two (q : Fin 2 → ℕ) [∀ i, NeZero (q i)] (φ) :
    betaSides n q (fun _ => true) φ = beta n (q 0) fun a => beta n (q 1) fun b => φ (inc 0 a + inc 1 b) := by
  simpa [betaSides] using piForm_two _ (fun i => beta_mem n (q i)) φ

theorem sum_totalSides (p : ι → Bool) (φ) : ∑ b : ι → Bool, (∏ i, if b i then 1 else -1) * totalSides n q (fun i => b i && p i) φ = betaSides n q p φ := by
  simp only [totalSides, piForm_apply, mul_sum, ← mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  simp only [← sum_mul, fun a : ι → _ => (Fintype.prod_sum fun i (b : Bool) =>
    (if b then 1 else -1) * (standard n (q i) + if b && p i then beta n (q i) else 0) (Pi.single (a i) 1)).symm]
  by_cases h : ∀ i, p i; · simp [betaSides, h, piForm_apply]
  rw [betaSides, ite_eq_right h]
  obtain ⟨i, h⟩ := not_forall.1 h
  exact sum_eq_zero fun _ _ => by rw [prod_eq_zero (mem_univ i) (by simp [h]), zero_mul]

variable {n q}

abbrev prod (Y : ι → Scheme n) : Nets (ι × Fin 2) n := Nets.pi fun i => (Y i).nets

variable {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i))

abbrev parts : ι → (prod Y).Parts := fun i => pi.parts (A := fun i => (Y i).nets) (γ i).parts

omit [NeZero n] in
def Cut.only {Y : Scheme n} {q} (γ : Y.Cut q) : Bool → Y.Cut q
  | true => γ
  | false => { γ with
    ideal p t w := if p ∨ t = 0 then Y.sec w else ⊥
    ideal_zero := by simp
    ideal_anti p w s t l := by dsimp only; split_ifs <;> simp_all
    mul_mem {p t t' _ _ _ _} a b := by
      split_ifs at a b with u v
      · rw [ite_eq_left (by simp only [add_eq_zero]; tauto)]; exact Y.forms.mul_mem a b
      all_goals simp_all
    cover {p} _ _ _ _ a b := ⟨0, by cases p <;> simp_all⟩
    incidence := γ.incidence.imp fun _ h ε p => (h ε p).imp fun _ h => ⟨h.1, h.2.1, fun i => (h.2.2 i).imp fun _ h =>
      ⟨h.1, Submodule.mem_iSup_of_mem true (by simpa using iSup_le (fun p => (γ.isIdeal p _).le _) h.2)⟩⟩ }

theorem tors_only {C : Type*} [Category* C] [Preadditive C] {N : (prod Y).Mod C} (t : Tors (parts γ) N) (b : ι → Bool) :
    Tors (parts fun i => (γ i).only (b i)) N := fun i => by dsimp only [parts]; cases b i <;> exact t i

variable (n q) in
theorem exists_long : ∃ W : ℕ, ∀ {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i)) (C : LenCat ℚ), ∃ (D : LenCat ℚ) (Φ : TorsCat (parts γ) C ⥤ D),
    Φ.Additive ∧ IsTower (totalSides n q) W Φ ∧ Long (parts γ) W (Nets.extend fun N => len (Φ.obj N)) :=
  (exists_factors n (fun i => width n (q i)) (fun i => (exists_sections n (q i)).choose) (fun i => (exists_sections n (q i)).choose_spec.choose)
    (fun i p => standard n (q i) + if p then beta n (q i) else 0) fun i p => add_mem (standard_mem _ _) (ite_mem.2 ⟨fun _ => beta_mem _ _, fun _ => zero_mem _⟩)).imp
    fun _ h Y γ => h (A := fun i => (Y i).nets) (fun i => (γ i).parts) fun i => by
      simp only [standard, sides, Bool.false_eq_true, ite_false, add_zero]; exact (exists_sections n (q i)).choose_spec.choose_spec.choose_spec.2 (γ i)

theorem copies_len {A : Nets (ι × Fin 2) n} {S : ι → A.Parts} {C D : LenCat ℚ} (Φ : TorsCat S C ⥤ D) [Φ.Additive] :
    Copies S (Nets.extend fun N => len (Φ.obj N)) := copies_extend Φ fun _ e => by simp [len_congr e]

variable (n q) in
theorem exists_total : ∃ W : ℕ, ∀ {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i)), ∃ F : Functional (parts γ) (totalSides n q) W, F.IsLong := by
  obtain ⟨W, h⟩ := exists_long n q
  refine ⟨7 * W, fun γ => ?_⟩
  choose D Φ _ t l using fun x : Stage => h γ x.cat
  exact (exists_functional (fun x => (t x).valid) (Ultrafilter.of_le _) fun x => copies_len (Φ x)).imp fun _ h => h.1 l

variable (n q) in
def totalBound : ℕ := (exists_total n q).choose

def total : Functional (parts γ) (totalSides n q) (totalBound n q) := ((exists_total n q).choose_spec γ).choose

theorem isLong_total : (total γ).IsLong := ((exists_total n q).choose_spec γ).choose_spec

variable (n q) in
def bound : ℕ := 2 ^ Fintype.card ι * totalBound n q

theorem signed_le {f : (ι → Bool) → ℝ} {x : ℕ → ℝ} (m : Monotone x) (h : ∀ b, |f b| ≤ totalBound n q * x (totalBound n q)) :
    |∑ b, (∏ i, if b i then 1 else -1) * f b| ≤ bound n q * x (bound n q) := by
  grw [abs_sum_le_sum_abs, ← @m _ (bound n q) (Nat.le_mul_of_pos_left (totalBound n q) (by positivity))]
  simpa [abs_prod, apply_ite abs, bound, mul_assoc] using sum_le_sum (s := univ) fun b _ => h b

def number : Functional (parts γ) (betaSides n q) (bound n q) where
  toFun ρ := ∑ b : ι → Bool, (∏ i, if b i then 1 else -1) * total (fun i => (γ i).only (b i)) ρ
  smul c ρ := by simp only [Functional.smul, mul_sum, mul_left_comm c]
  valid' C := by
    have v (b : ι → Bool) := (total fun i => (γ i).only (b i)).valid' C
    refine ⟨⟨fun t => signed_le (size_mono _ _) fun b => (v b).abs_le (tors_only γ t b), fun t e => ?_⟩, fun {N p} t k => ?_⟩
    · simpa only [mul_sub, sum_sub_distrib] using signed_le ((defect_mono _ _).add (defect_mono _ _)) fun b => (v b).ext (tors_only γ t b) e
    have := signed_le (defect_mono _ N) fun b => (v b).side (p := fun i => b i && p i) (tors_only γ t b) fun i => by
      dsimp only [parts]; cases b i
      exacts [pi.kills fun _ _ s m => by simp [show s = 0 by simpa [Cut.only] using m], k i]
    simpa only [mul_sub, sum_sub_distrib, sum_totalSides] using this

theorem isLong_number : (number γ).IsLong := fun C k N P t e => by
  have := signed_le ((defect_mono _ (N k)).add fun _ _ l => sum_le_sum fun j _ => defect_mono _ (P j) l)
    fun b => isLong_total (fun i => (γ i).only (b i)) C k N P (tors_only γ t b) e
  simpa only [number, mul_sub, sum_sub_distrib, mul_sum (range k), sum_comm (t := range k)] using this

abbrev single (Y : Scheme n) {C : Type*} [Category* C] [Preadditive C] : Y.nets.Mod C ⥤ (prod fun _ : Unit => Y).Mod C := (pi.unit Y.nets).res 0

variable (n) in
theorem exists_number (q : ℕ) [NeZero q] : ∃ W : ℕ, ∀ {Y : Scheme n} (γ : Y.Cut q),
    ∃ F : Functional (fun _ : Unit => γ.parts) (fun p => if p () then beta n q else 0) W,
      F.IsLong ∧ ∀ ρ, F ρ = number (fun _ : Unit => γ) (ρ ∘ (pi.unit Y.nets).block) := by
  refine (Functional.comap Unit (Unit × Fin 2) n (bound n fun _ : Unit => q) Unit (Fin 2) n 1 pi.unitDeg).imp fun W h Y γ => ?_
  obtain ⟨G, l, e⟩ := h (number fun _ : Unit => γ) (S' := fun _ => γ.parts) (pi.unit Y.nets) id fun _ => pi.unit_keeps γ.parts
  refine ⟨⟨G, G.smul, fun C => (congrArg (Valid _ · W _) (funext fun p => LinearMap.ext fun φ => ?_)).mp (G.valid' C)⟩, l (isLong_number _), e⟩
  cases z : p () <;> simp only [betaSides, comp_id, Unique.forall_iff, PUnit.default_eq_unit, z]
  exacts [rfl, piForm_unique _ _ _ (beta_mem n q)]

variable (n) in
def Cut.bound (q : ℕ) [NeZero q] : ℕ := (exists_number n q).choose

section
variable {Y : Scheme n} {q : ℕ} [NeZero q] (γ : Y.Cut q)

def Cut.number : Functional (fun _ : Unit => γ.parts) (fun p => if p () then beta n q else 0) (Cut.bound n q) := ((exists_number n q).choose_spec γ).choose

theorem Cut.isLong_number : γ.number.IsLong := ((exists_number n q).choose_spec γ).choose_spec.1

theorem Cut.number_eq {C : Type*} [Category* C] [Abelian C] [SemiLength C] (N : Y.nets.Mod C) :
    γ.number N.ranks = Scheme.number (fun _ : Unit => γ) (Y.single.obj N).ranks := ((exists_number n q).choose_spec γ).choose_spec.2 _

end

variable (n q) in
theorem exists_tower : ∃ W : ℕ, ∀ {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i)) (C : LenCat ℚ),
    ∃ (D : LenCat ℚ) (Φ : TorsCat (parts γ) C ⥤ D), Φ.Additive ∧ IsTower (totalSides n q) W Φ :=
  (exists_long n q).imp fun _ h _ γ C => let ⟨D, Φ, a, t, _⟩ := h γ C; ⟨D, Φ, a, t⟩

def towerCat (x : Stage) : LenCat ℚ := ((exists_tower n q).choose_spec γ x.cat).choose

def tower' (x : Stage) : TorsCat (parts γ) x.cat ⥤ towerCat γ x := ((exists_tower n q).choose_spec γ x.cat).choose_spec.choose

instance (x) : (tower' γ x).Additive := ((exists_tower n q).choose_spec γ x.cat).choose_spec.choose_spec.1

theorem isTower' (x) : IsTower (totalSides n q) (exists_tower n q).choose (tower' γ x) := ((exists_tower n q).choose_spec γ x.cat).choose_spec.choose_spec.2

abbrev tower (x : Stage) (C : LenCat ℚ) : TorsCat (parts γ) C ⥤ towerCat γ x := TorsCat.map _ (x.emb C) ⋙ tower' γ x

theorem isTower (x : Stage) (C) [x.Has C] : IsTower (totalSides n q) (exists_tower n q).choose (tower γ x C) := (isTower' γ x).map _

variable (n q)

theorem tower_rank : ∃ W : ℕ, ∀ {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i)) (x : Stage) {C} [x.Has C] {M N : TorsCat (parts γ) C} (u : M ⟶ N),
    len (kernel ((tower γ x C).map u)) ≤ W * ((prod Y).size W (kernel u.hom) + (prod Y).defect W M.obj + (prod Y).defect W N.obj) ∧
    len (cokernel ((tower γ x C).map u)) ≤ W * ((prod Y).size W (cokernel u.hom) + (prod Y).defect W M.obj + (prod Y).defect W N.obj) :=
  (IsNearlyExact.rank ι (ι × Fin 2) n _).imp fun _ h _ γ x C _ => h (isTower γ x C).1

theorem tower_len : ∃ W : ℕ, ∀ {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i)) {C : LenCat ℚ} (N : TorsCat (parts γ) C), ∀ δ > 0, ∀ᶠ x in Stage.late,
    |len ((tower γ x C).obj N) - total γ N.obj.ranks| ≤ W * (prod Y).defect W N.obj + δ :=
  (Functional.late ι (ι × Fin 2) n (totalBound n q + (exists_tower n q).choose)).imp fun _ h _ γ C N => by
    simpa only [fun x : Stage => extend_eq (F := fun N => len ((tower' γ x).obj N)) (N.2.map (x.emb C))] using!
      h ((total γ).mono le_self_add) (fun x => (isTower' γ x).valid.mono le_add_self) (fun _ => copies_len _) N.2

variable {f : ι₁ → ι} {g : ι₂ → ι} (h : Bijective (Sum.elim f g))

variable {n q} in
abbrev after (x : Stage) {C : LenCat ℚ} (N : TorsCat (parts γ) C) : (prod fun i => Y (g i)).Mod (towerCat (fun i => γ (f i)) x) :=
  ((pi.splitting (fun i => (γ i).parts) h.1).curry N).map (tower (fun i => γ (f i)) x C)

variable {n q} in
abbrev step {W} {C D : LenCat ℚ} {Φ : TorsCat (parts fun i => γ (f i)) C ⥤ D} [Φ.Additive] (t : IsTower (totalSides n fun i => q (f i)) W Φ) :
    Splitting.Step n W (pi.push (κ := Fin 2) f) (pi.push g) f g := ⟨pi.splitting (fun i => (γ i).parts) h.1, Φ, t⟩

theorem after_le : ∀ V, ∃ W : ℕ, ∀ {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i)) (x : Stage) {C} [x.Has C] (N : TorsCat (parts γ) C),
    Nets.size _ V (after γ h x N) ≤ W * (prod Y).size W N.obj ∧ Nets.defect _ V (after γ h x N) ≤ W * (prod Y).defect W N.obj := fun V => by
  obtain ⟨a, s⟩ := Splitting.Step.exists_size n (exists_tower n fun i => q (f i)).choose (pi.push (κ := Fin 2) f) (pi.push g) f g V
  obtain ⟨b, d⟩ := Splitting.Step.exists_defect n (exists_tower n fun i => q (f i)).choose (pi.push (κ := Fin 2) f) (pi.push g) f g V
  exact ⟨a + b, fun γ x C _ N => ⟨(s (step γ h (isTower _ x C)) N).trans (size_le le_self_add _), .trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (defect_nonneg ..))) ((d (step γ h (isTower _ x C)) N).trans (defect_le le_add_self _))⟩⟩

theorem fubini : ∃ W : ℕ, ∀ {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i)) {C : LenCat ℚ} (N : TorsCat (parts γ) C), ∀ δ > 0, ∀ᶠ x in Stage.late,
    |total (fun i => γ (g i)) (after γ h x N).ranks - total γ N.obj.ranks| ≤ W * (prod Y).defect W N.obj + δ := by
  obtain ⟨V, o, l⟩ := ((piSides_le (fun i => width n (q (g i))) fun i p => standard n (q (g i)) + if p then beta n (q (g i)) else 0).and
    (Filter.eventually_ge_atTop (totalBound n (fun i => q (g i)) + (exists_tower n fun i => q (f i)).choose))).exists
  obtain ⟨U, v⟩ := Splitting.Step.exists_valid n V (pi.push (κ := Fin 2) f) (pi.push g) f g
  refine (Functional.late ι (ι × Fin 2) n (totalBound n q + U)).imp fun _ k Y γ C N δ p => ?_
  let s (x) := step γ h ((isTower' (fun i => γ (f i)) x).mono (le_of_add_le_right l))
  have e : totalSides n q = Splitting.Step.sides (pi.push f) (pi.push g) f g (totalSides n fun i => q (f i)) (totalSides n fun i => q (g i)) :=
    funext fun _ => LinearMap.ext fun φ => piForm_split _ _ φ h
  refine (k ((total γ).mono le_self_add) (F := fun x => Nets.extend fun N => total (fun i => γ (g i)) ((s x).F.obj N).obj.ranks)
    (fun x => e ▸ (v (s x) ((total fun i => γ (g i)).valid.mono (le_of_add_le_left l)) o).mono le_add_self)
    (fun x => copies_extend ((s x).F ⋙ ObjectProperty.ι _) (F := fun N => total (fun i => γ (g i)) N.ranks) fun _ e => ?_) N.2 δ p).mono fun x => ?_
  · rw [Mod.ranks_congr e, Mod.ranks_sum, Functional.smul, Fintype.card_fin]
  · rw [extend_eq (N.2.map (x.emb C))]
    exact le_of_eq_of_le (congrArg (|total (fun i => γ (g i)) · - _|)
      (Mod.ranks_congr ((Mod.mapFunctor _ (tower' (fun i => γ (f i)) x)).mapIso ((s x).s.curryIso N (x.emb C)))).symm)

theorem total_reindex (h : Bijective f) : ∃ W : ℕ, ∀ {Y : ι → Scheme n} (γ : ∀ i, (Y i).Cut (q i)) {C : LenCat ℚ} {N : (prod Y).Mod C}, Tors (parts γ) N →
    |total (fun i => γ (f i)) (((pi.hom (fun i => (Y i).nets) h.1).res 0).obj N).ranks - total γ N.ranks| ≤ W * (prod Y).defect W N := by
  obtain ⟨V, c⟩ := Functional.comap ι₁ (ι₁ × Fin 2) n (totalBound n fun i => q (f i)) ι (ι × Fin 2) n 1 (pi.push f)
  refine (Functional.unique.{0} ι (ι × Fin 2) n (V + totalBound n q)).imp fun W u Y γ C N t => ?_
  obtain ⟨G, -, e⟩ := c (total fun i => γ (f i)) (S' := parts γ) (pi.hom (fun i => (Y i).nets) h.1) f fun _ => pi.hom_keeps (fun i => (Y i).nets) h.1 _
  refine le_of_eq_of_le (congrArg (|· - _|) (e N.ranks).symm) (u ⟨G, G.smul, fun C =>
    (congrArg (Valid _ · _ _) (funext fun p => LinearMap.ext fun φ => ?_)).mpr ((G.valid' C).mono le_self_add)⟩ ((total γ).mono le_add_self) t)
  refine (piForm_split (f := f) (g := Empty.elim) _ _ φ ⟨h.1.sumElim nofun nofun, .of_comp (g := Sum.inl) h.2⟩).trans ?_
  simp only [piForm_empty, map_zero, zero_add]; rfl

theorem total_empty [IsEmpty ι] {C : LenCat ℚ} (N : (prod Y).Mod C) : total γ N.ranks = len (N.obj 0) := by
  simpa [totalSides, piForm_empty, defect, sub_eq_zero] using (total γ).valid.side (N := N) (p := isEmptyElim) isEmptyElim isEmptyElim

end SteinbergForms.Lifting.Scheme
