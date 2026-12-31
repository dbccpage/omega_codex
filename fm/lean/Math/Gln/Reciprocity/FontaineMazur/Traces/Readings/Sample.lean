import Gln.Reciprocity.FontaineMazur.Traces.Readings.Order

noncomputable section

open Finset

namespace FontaineMazurTheory.Traces.Rep

variable (R : Rep) (n : ℕ)

def sampleSpan : Submodule (ZMod (R.ℓ ^ n)) (R.Copy → R.Γ → ZMod (R.ℓ ^ n)) :=
  .span _ (Set.range fun x : R.Copy × R.Γ => fun c g => if c = x.1 then R.trMod n (x.2 * g) else 0)

def Sample : Type := R.sampleSpan n

instance : AddCommGroup (R.Sample n) := inferInstanceAs (AddCommGroup (R.sampleSpan n))

instance : Module (ZMod (R.ℓ ^ n)) (R.Sample n) := inferInstanceAs (Module _ (R.sampleSpan n))

def read (c : R.Copy) (g : R.Γ) : R.Sample n →ₗ[ZMod (R.ℓ ^ n)] ZMod (R.ℓ ^ n) where
  toFun v := (show R.sampleSpan n from v).1 c g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vec (c : R.Copy) (g : R.Γ) : R.Sample n :=
  show R.sampleSpan n from ⟨_, Submodule.subset_span ⟨(c, g), rfl⟩⟩

@[simp] theorem read_vec (c c' : R.Copy) (g g' : R.Γ) :
    R.read n c' g' (R.vec n c g) = if c' = c then R.trMod n (g * g') else 0 := rfl

variable {R n}

theorem Sample.ext {v v' : R.Sample n} (h : ∀ c g, R.read n c g v = R.read n c g v') : v = v' :=
  Subtype.ext (funext₂ h)

theorem span_vec : Submodule.span (ZMod (R.ℓ ^ n))
    (Set.range fun x : R.Copy × R.Γ => R.vec n x.1 x.2) = ⊤ :=
  (Submodule.span_range_subtype_eq_top_iff (R.sampleSpan n) _).2 rfl

theorem Sample.hom_ext {W : Type} [AddCommGroup W] [Module (ZMod (R.ℓ ^ n)) W]
    {f f' : R.Sample n →ₗ[ZMod (R.ℓ ^ n)] W} (h : ∀ c g, f (R.vec n c g) = f' (R.vec n c g)) :
    f = f' := LinearMap.ext_on_range span_vec fun x => h x.1 x.2

@[elab_as_elim] theorem Sample.induction {P : R.Sample n → Prop} (vec : ∀ c g, P (R.vec n c g))
    (add : ∀ v v', P v → P v' → P (v + v')) (smul : ∀ (a : ZMod (R.ℓ ^ n)) v, P v → P (a • v))
    (v : R.Sample n) : P v := by
  have : v ∈ Submodule.span (ZMod (R.ℓ ^ n)) (Set.range fun x : R.Copy × R.Γ => R.vec n x.1 x.2) := by
    simp [span_vec]
  induction this using Submodule.span_induction with
  | mem x h => obtain ⟨x, rfl⟩ := h; exact vec ..
  | zero => simpa using smul 0 _ (vec 1 1)
  | add x y _ _ hx hy => exact add x y hx hy
  | smul a x _ hx => exact smul a x hx

theorem exists_matrix (c : R.Copy) (v : R.Sample n) :
    ∃ A, ∀ g, R.read n c g v = (A * matrixMod R.ρ n g).trace := by
  induction v using Sample.induction with
  | vec c' g' =>
    by_cases h : c = c'
    · exact ⟨matrixMod R.ρ n g', fun g => by simp [h, trMod_eq_trace]⟩
    · exact ⟨0, by simp [h]⟩
  | add v v' h h' =>
    obtain ⟨A, h⟩ := h
    obtain ⟨A', h'⟩ := h'
    exact ⟨A + A', by simp [h, h', add_mul]⟩
  | smul a v h =>
    obtain ⟨A, h⟩ := h
    exact ⟨a • A, by simp [h]⟩

theorem read_eq_sum (c : R.Copy) (g : R.Γ) : R.read n c g =
    ∑ i, PadicInt.toZModPow n (R.order.coord g i) • R.read n c (R.order.basis i) :=
  Sample.hom_ext fun c' g' => by
    by_cases h : c = c' <;> simp [h, R.trMod_mul_comm n g', R.trMod_mul n g]

variable (R n)

def coordinates : R.Sample n →ₗ[ZMod (R.ℓ ^ n)] R.Copy × R.Index → ZMod (R.ℓ ^ n) :=
  .pi fun x => R.read n x.1 (R.order.basis x.2)

theorem coordinates_injective : Function.Injective (R.coordinates n) := fun v v' h =>
  Sample.ext fun c g => by
    have (i : R.Index) : R.read n c (R.order.basis i) v = R.read n c (R.order.basis i) v' :=
      congrFun h (c, i)
    simp [read_eq_sum c g, this]

instance : Fintype (R.Sample n) := .ofInjective _ (R.coordinates_injective n)

theorem card_sample : ∃ e ≤ n * (Fintype.card R.Copy * Fintype.card R.Index),
    Nat.card (R.Sample n) = R.ℓ ^ e := by
  rw [← Nat.dvd_prime_pow R.prime.1, pow_mul]
  simpa using
    AddSubgroup.card_dvd_of_injective (R.coordinates n).toAddMonoidHom (R.coordinates_injective n)

variable {R n}

theorem read_translate_vec (a b : R.Γ) (c c' : R.Copy) (g g' : R.Γ) :
    R.read n c g (R.vec n (R.copy a * c' * (R.copy b)⁻¹) (a * g' * b⁻¹)) =
      R.read n ((R.copy a)⁻¹ * c * R.copy b) (b⁻¹ * g * a) (R.vec n c' g') := by
  rw [read_vec, read_vec]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ ?_ rfl
  · rw [h]; group
  · rw [← h]; group
  · simp only [mul_assoc, R.trMod_mul_comm n a]

theorem exists_translate (a b : R.Γ) (v : R.Sample n) : ∃ v', ∀ c g,
    R.read n c g v' = R.read n ((R.copy a)⁻¹ * c * R.copy b) (b⁻¹ * g * a) v := by
  induction v using Sample.induction with
  | vec c' g' => exact ⟨_, fun c g => read_translate_vec ..⟩
  | add v v' h h' =>
    obtain ⟨w, h⟩ := h
    obtain ⟨w', h'⟩ := h'
    exact ⟨w + w', by simp [h, h']⟩
  | smul t v h =>
    obtain ⟨w, h⟩ := h
    exact ⟨t • w, by simp [h]⟩

variable (R n)

def translate (a b : R.Γ) : R.Sample n ≃ₗ[ZMod (R.ℓ ^ n)] R.Sample n :=
  have spec (a b : R.Γ) (v : R.Sample n) := (exists_translate a b v).choose_spec
  { toFun v := (exists_translate a b v).choose
    invFun v := (exists_translate a⁻¹ b⁻¹ v).choose
    map_add' v v' := Sample.ext fun c g => by rw [map_add, spec, spec, spec, map_add]
    map_smul' t v := Sample.ext fun c g => by rw [map_smul, spec, spec, map_smul]; rfl
    left_inv v := Sample.ext fun c g => by dsimp only; rw [spec, spec]; simp [mul_assoc]
    right_inv v := Sample.ext fun c g => by dsimp only; rw [spec, spec]; simp [mul_assoc] }

@[simp] theorem read_translate (a b : R.Γ) (c : R.Copy) (g : R.Γ) (v : R.Sample n) :
    R.read n c g (R.translate n a b v) = R.read n ((R.copy a)⁻¹ * c * R.copy b) (b⁻¹ * g * a) v :=
  (exists_translate a b v).choose_spec c g

@[simp] theorem translate_symm (a b : R.Γ) : (R.translate n a b).symm = R.translate n a⁻¹ b⁻¹ :=
  LinearEquiv.ext fun _ => rfl

@[simp] theorem translate_vec (a b : R.Γ) (c : R.Copy) (g : R.Γ) :
    R.translate n a b (R.vec n c g) = R.vec n (R.copy a * c * (R.copy b)⁻¹) (a * g * b⁻¹) :=
  Sample.ext fun _ _ => by rw [read_translate, read_translate_vec]

def leftAut : R.Γ →* R.Sample n ≃ₗ[ZMod (R.ℓ ^ n)] R.Sample n :=
  .mk' (R.translate n · 1) fun a b => LinearEquiv.ext fun v => Sample.ext fun c g => by
    simp [mul_assoc]

def left : R.Γ →* Equiv.Perm (R.Sample n) :=
  .mk' (fun a => (R.translate n a 1).toEquiv) fun a b => Equiv.ext fun v => Sample.ext fun c g => by
    simp [mul_assoc]

def right : R.Γ →* Equiv.Perm (R.Sample n) :=
  .mk' (fun b => (R.translate n 1 b).toEquiv) fun a b => Equiv.ext fun v => Sample.ext fun c g => by
    simp [mul_assoc]

theorem left_apply (a : R.Γ) (v : R.Sample n) : R.left n a v = R.translate n a 1 v := rfl

theorem right_apply (b : R.Γ) (v : R.Sample n) : R.right n b v = R.translate n 1 b v := rfl

theorem leftAut_apply (a : R.Γ) : R.leftAut n a = R.translate n a 1 := rfl

variable {n}

theorem translate_eq_self (le : R.copyLevel ≤ n) {a b : R.Γ} (ha : a ∈ R.level n)
    (hb : b ∈ R.level n) (v : R.Sample n) : R.translate n a b v = v := Sample.ext fun c g => by
  obtain ⟨A, hA⟩ := exists_matrix c v
  simp [R.copy_eq_one.2 (R.level_le_level le ha), R.copy_eq_one.2 (R.level_le_level le hb), hA,
    MonoidHom.mem_ker.1 ha, MonoidHom.mem_ker.1 (inv_mem hb)]

theorem level_le_ker_left (le : R.copyLevel ≤ n) : R.level n ≤ (R.left n).ker := fun _ h =>
  Equiv.ext (R.translate_eq_self le h (one_mem _))

theorem level_le_ker_right (le : R.copyLevel ≤ n) : R.level n ≤ (R.right n).ker := fun _ h =>
  Equiv.ext (R.translate_eq_self le (one_mem _) h)

theorem sum_smul_leftAut {ι : Type} {s : Finset ι} {a : ι → ℤ_[R.ℓ]} {g : ι → R.Γ}
    (keeps : ∀ i ∈ s, R.copy (g i) = 1) (h : ∑ i ∈ s, a i • R.ρ (g i) = 0) (v : R.Sample n) :
    ∑ i ∈ s, PadicInt.toZModPow n (a i) • R.leftAut n (g i) v = 0 := Sample.ext fun c x => by
  obtain ⟨A, hA⟩ := exists_matrix c v
  have : ∑ i ∈ s, PadicInt.toZModPow n (a i) • matrixMod R.ρ n (g i) = 0 := by
    ext i j
    simpa [Matrix.sum_apply] using congrArg (fun B => PadicInt.toZModPow n (B i j)) h
  have := congrArg (fun B => (A * (matrixMod R.ρ n x * B)).trace) this
  simp only [mul_sum, Matrix.trace_sum, mul_zero, Matrix.trace_zero] at this
  rw [map_sum, map_zero, ← this]
  exact sum_congr rfl fun i hi => by simp [leftAut_apply, keeps i hi, hA]

end FontaineMazurTheory.Traces.Rep
