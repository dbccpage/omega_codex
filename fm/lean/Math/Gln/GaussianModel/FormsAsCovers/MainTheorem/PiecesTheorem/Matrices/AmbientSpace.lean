import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.GeneratorGraph

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model

local notation "I" => ℕ × ℕ × ℕ

abbrev Up (K : Type) [OpField K] : Type := UltraPower (UltraPower (UltraPower K late) late) late

variable {K F : Type} [OpField K] [OpField F] [Consts K F]

theorem mk₃_eq_zero {a : I → K} : mk₃ a = 0 ↔ Tendsto (‖a ·‖) tripleUltrafilter (𝓝 0) := by
  simpa using mk₃_eq_iff (a := a) (b := 0)

theorem null_iff {a : I → K} : mk₃ a = 0 ↔ ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ‖a q‖ ≤ ε := by
  simp [mk₃_eq_zero, Metric.nhds_basis_closedBall.tendsto_right_iff]

theorem null_of_le {R R' : Type} [OpField R] [OpField R'] {a : I → K} {b : I → R} {c : I → R'} (h : mk₃ b = 0) (k : mk₃ c = 0)
    (l : ∀ q, ‖a q‖ ≤ ‖b q‖ + ‖c q‖) : mk₃ a = 0 :=
  mk₃_eq_zero.2 (squeeze_zero (fun _ => norm_nonneg _) l (by simpa using (mk₃_eq_zero.1 h).add (mk₃_eq_zero.1 k)))

theorem null_mono {R : Type} [OpField R] {a : I → K} {b : I → R} (h : mk₃ b = 0) (l : ∀ q, ‖a q‖ ≤ ‖b q‖) : mk₃ a = 0 :=
  null_of_le h h fun q => (l q).trans (by simp)

theorem mk₃_congr {a b : I → K} (h : ∀ᶠ q in tripleUltrafilter, a q = b q) : mk₃ a = mk₃ b :=
  mk₃_eq_iff.2 (tendsto_const_nhds.congr' (h.mono fun _ e => by simp [e]))

variable (K F) in
def nulls : AddSubgroup (I → F) where
  carrier := {z | ∃ (y : I → F) (a : I → K), mk₃ y = 0 ∧ mk₃ a = 0 ∧ ∀ q, ∃ u w, z q = ev (y q) * u + w * emb K F (a q)}
  zero_mem' := ⟨0, 0, map_zero _, map_zero _, fun _ => ⟨0, 0, by simp⟩⟩
  neg_mem' := fun ⟨y, a, h, k, e⟩ => ⟨y, a, h, k, fun q => let ⟨u, w, e⟩ := e q; ⟨-u, -w, by simp [e, add_comm]⟩⟩
  add_mem' := by
    rintro z z' ⟨y, a, h, k, e⟩ ⟨y', a', h', k', e'⟩
    choose Y p p' l using fun q => exists_gcd (y q) (y' q)
    choose A r r' m using fun q => exists_gcd_left (a q) (a' q)
    refine ⟨Y, A, null_of_le h h' l, null_of_le k k' m, fun q => ?_⟩
    obtain ⟨⟨u, w, e⟩, u', w', e'⟩ := And.intro (e q) (e' q)
    refine ⟨ev (y q) * u + ev (y' q) * u', w * emb K F (a q) + w' * emb K F (a' q), ?_⟩
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, p, p', add_mul, mul_assoc, mul_assoc, ← map_mul, ← map_mul, r, r', Pi.add_apply, e, e']; abel

variable {z : I → F}

theorem mem_nulls : z ∈ nulls K F ↔ ∃ (y : I → F) (a : I → K), mk₃ y = 0 ∧ mk₃ a = 1 ∧ ∀ q, ev (y q) ∣ z q * emb K F (a q) := by
  refine ⟨fun ⟨y, a, h, k, e⟩ => ?_, fun ⟨y, a, h, k, e⟩ => ⟨y, 1 - a, h, by simp [k], fun q => (e q).imp fun u e => ⟨z q, by simp [← e, mul_sub]⟩⟩⟩
  choose b r using fun q => OpField.regular (a q)
  refine ⟨y, 1 - b * a, h, by simp [k], fun q => ?_⟩
  obtain ⟨u, w, e⟩ := e q
  have : a q * (1 - b * a) q = 0 := by simp [mul_sub, ← mul_assoc, r]
  rw [e, add_mul, mul_assoc w, ← map_mul, this]; simp [mul_assoc]

variable (K F) in
def AmbientSpace : Type := (I → F) ⧸ nulls K F deriving AddCommGroup

variable (K) in
def vec : (I → F) →+ AmbientSpace K F := QuotientAddGroup.mk' _

theorem vec_surjective : Function.Surjective (vec K (F := F)) := QuotientAddGroup.mk'_surjective _

theorem vec_eq_zero : vec K z = 0 ↔ z ∈ nulls K F := QuotientAddGroup.eq_zero_iff _

theorem vec_share {y : I → F} (h : mk₃ y = 0) (k : ∀ q, ev (y q) ∣ z q) : vec K z = 0 :=
  vec_eq_zero.2 (mem_nulls.2 ⟨y, 1, h, map_one _, by simpa using k⟩)

theorem vec_eq_vec {w : I → F} (h : vec K (fun q => z q - w q) = 0) : vec K z = vec K w := sub_eq_zero.1 ((map_sub ..).symm.trans h)

theorem vec_congr {w : I → F} (h : ∀ᶠ q in tripleUltrafilter, z q = w q) : vec K z = vec K w := by
  classical
  exact vec_eq_vec (vec_share (y := fun q => if z q = w q then 0 else 1) ((mk₃_congr (b := 0) (h.mono fun _ e => by simp [e])).trans (map_zero _))
    fun q => by by_cases e : z q = w q <;> simp [e])

theorem exists_left (s : Up F) (v : AmbientSpace K F) : ∃ w, ∀ a z, mk₃ a = s → vec K z = v → w = vec K fun q => ev (a q) * z q := by
  obtain ⟨⟨a, rfl⟩, z, rfl⟩ := And.intro (mk₃_surjective s) (vec_surjective v)
  refine ⟨vec K fun q => ev (a q) * z q, fun b w h k => .trans (b := vec K fun q => ev (b q) * z q) (vec_eq_vec ?_) (vec_eq_vec ?_)⟩
  · exact vec_share (y := a - b) (by simp [h]) fun q => ⟨z q, by simp [sub_mul]⟩
  obtain ⟨y, c, p, o, e⟩ := mem_nulls.1 (vec_eq_zero.1 (show vec K (z - w) = 0 by simp [k]))
  exact vec_eq_zero.2 (mem_nulls.2 ⟨b * y, c, by simp [p], o, fun q => by simpa [← mul_sub, mul_assoc] using mul_dvd_mul_left (ev (b q)) (e q)⟩)

theorem exists_right (s : Up K) (v : AmbientSpace K F) : ∃ w, ∀ a z, mk₃ a = s → vec K z = v → w = vec K fun q => z q * emb K F (a q) := by
  obtain ⟨⟨a, rfl⟩, z, rfl⟩ := And.intro (mk₃_surjective s) (vec_surjective v)
  refine ⟨vec K fun q => z q * emb K F (a q), fun b w h k => .trans (b := vec K fun q => z q * emb K F (b q)) (vec_eq_vec ?_) (vec_eq_vec ?_)⟩
  · exact vec_eq_zero.2 ⟨0, a - b, map_zero _, by simp [h], fun q => ⟨0, z q, by simp [mul_sub]⟩⟩
  obtain ⟨y, c, p, o, e⟩ := vec_eq_zero.1 (show vec K (z - w) = 0 by simp [k])
  choose x r using fun q => OpField.regular (c q * b q)
  refine vec_eq_zero.2 ⟨y, x * (c * b), p, by simp [o], fun q => ?_⟩
  obtain ⟨u, t, e⟩ := e q
  refine ⟨u * emb K F (b q), t * emb K F (c q * b q), ?_⟩
  simp only [Pi.mul_apply, Pi.sub_apply] at e ⊢
  rw [mul_assoc t, ← map_mul, ← mul_assoc _ (x q), r, ← sub_mul, e]; simp [add_mul, mul_assoc]

instance : SMul (Up F) (AmbientSpace K F) := ⟨fun s v => (exists_left s v).choose⟩
instance : SMul (Up K)ᵐᵒᵖ (AmbientSpace K F) := ⟨fun s v => (exists_right s.unop v).choose⟩

theorem smul_vec (a z : I → F) : mk₃ a • vec K z = vec K fun q => ev (a q) * z q := (exists_left ..).choose_spec _ _ rfl rfl
theorem op_vec (a : I → K) (z : I → F) : op (mk₃ a) • vec K z = vec K fun q => z q * emb K F (a q) := (exists_right ..).choose_spec _ _ rfl rfl

instance : Module (Up F) (AmbientSpace K F) := by
  refine .ofMinimalAxioms ?_ ?_ ?_ ?_ <;>
    simp only [mk₃_surjective.forall, vec_surjective.forall, ← map_add, ← map_mul, ← map_one (mk₃ (R := F)), smul_vec] <;>
    intros <;> congr 1 <;> ext1 <;> simp [mul_add, add_mul, mul_assoc]

instance : Module (Up K)ᵐᵒᵖ (AmbientSpace K F) := by
  refine .ofMinimalAxioms ?_ ?_ ?_ ?_ <;>
    simp only [MulOpposite.forall, mk₃_surjective.forall, vec_surjective.forall, ← op_add, ← op_mul, ← op_one, ← map_add, ← map_mul, ← map_one (mk₃ (R := K)), op_vec] <;>
    intros <;> congr 1 <;> ext1 <;> simp [mul_add, add_mul, mul_assoc]

instance : SMulCommClass (Up F) (Up K)ᵐᵒᵖ (AmbientSpace K F) := ⟨by
  simp only [MulOpposite.forall, mk₃_surjective.forall, vec_surjective.forall, smul_vec, op_vec, mul_assoc, implies_true]⟩

theorem exists_slow {α : I → Type} [∀ q, Nonempty (α q)] (f : ∀ q, α q → ℝ) (h : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ x, f q x ≤ ε) :
    ∃ x : ∀ q, α q, ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, f q (x q) ≤ ε := by
  refine (Free.exists_tendsto (l := tripleUltrafilter.1) (ℓ := 𝓝 0) (fun q x => max (f q x) 0) fun V m => ?_).imp fun x t ε p =>
    (t.eventually_le_const p).mono fun _ => (le_max_left ..).trans
  obtain ⟨ε, p, l⟩ := Metric.nhds_basis_closedBall.mem_iff.1 m
  exact (h ε p).mono fun q => .imp fun x k => l (by simp [abs_of_nonneg, k, p.le])

theorem exists_slow' {α : I → Type} (p : ∀ q, α q → Prop) (f : ∀ q, α q → ℝ) (n : ∀ q, ∃ x, p q x) (h : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ x, p q x ∧ f q x ≤ ε) :
    ∃ x : ∀ q, α q, (∀ q, p q (x q)) ∧ ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, f q (x q) ≤ ε :=
  have := fun q => nonempty_subtype.2 (n q)
  let ⟨x, l⟩ := exists_slow (α := fun q => Subtype (p q)) (f · ·) fun ε z => (h ε z).mono fun _ ⟨x, k, l⟩ => ⟨⟨x, k⟩, l⟩
  ⟨fun q => x q, fun q => (x q).2, l⟩

theorem vec_small (h : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ y a u w, ‖y‖ ≤ ε ∧ ‖a‖ ≤ ε ∧ z q = ev y * u + w * emb K F a) : vec K z = 0 := by
  have : ∀ q, Nonempty {x : F × K // ∃ u w, z q = ev x.1 * u + w * emb K F x.2} := fun q => ⟨(1, 0), z q, 0, by simp⟩
  obtain ⟨x, l⟩ := exists_slow (α := fun q => {x : F × K // ∃ u w, z q = ev x.1 * u + w * emb K F x.2}) (fun _ x => max ‖x.1.1‖ ‖x.1.2‖)
    fun ε p => (h ε p).mono fun _ ⟨y, a, u, w, l, k, e⟩ => ⟨⟨(y, a), u, w, e⟩, max_le l k⟩
  exact vec_eq_zero.2 ⟨(x · |>.1.1), (x · |>.1.2), null_iff.2 fun ε p => (l ε p).mono fun _ => (le_max_left ..).trans,
    null_iff.2 fun ε p => (l ε p).mono fun _ => (le_max_right ..).trans, (x · |>.2)⟩

end FormsAsCovers.Summit.Prime.Yoneda
