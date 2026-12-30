import Gln.GaussianModel.RankTwo.BaseField.RayClass.ArtinMap
import Gln.GaussianModel.RankTwo.BaseField.RayClass.DegreeOnePrimes

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Filter Topology MulAction
open GaussianFoundations.Ideles (Place pnorm DegOne primeClass Onto)
open Maass.Legs hiding Splits
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Y Z : Flow} {div : Place F → L.Div}

theorem map_eq_of_isConj {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative Y] (a : G →ₜ* Y) {u w} (h : IsConj u w) : a u = a w := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h; simp [mul_comm' (a g)]

theorem card_le_fixed [IsMulCommutative Y] {S : Subgroup Z} [S.FiniteIndex] (a : S →ₜ* Y) {P : Type} {c : P → Y} (inj : c.Injective) {u : Z}
    (h : ∀ p, ∃ w : S, IsConj u w ∧ a w = c p) : Nat.card P ≤ fixed (toPermHom Z (Z ⧸ S) u) ∧ (fixed (toPermHom Z (Z ⧸ S) u) ≤ Nat.card P →
      ∀ w : S, IsConj u w → (∃ p, a w = c p) ∧ ∀ (w' : S) (g : Z), g * w * g⁻¹ = w' → a w = a w' → g ∈ S) := by
  have conj {w} (h : IsConj u w) : ∃ g, g⁻¹ * u * g = w := (isConj_iff.1 h).elim fun g e => ⟨g⁻¹, by simpa⟩
  choose w k e using h
  choose g k using fun p => conj (k p)
  have label p (x : Z) (y : S) (h : x⁻¹ * u * x = y) (q : (g p : Z ⧸ S) = x) : a y = c p :=
    (map_eq_of_isConj a (isConj_iff.2 ⟨⟨_, QuotientGroup.eq.1 q⟩, Subtype.ext (by simp [← h, ← k, mul_assoc])⟩)).trans (e p)
  let f p : {x // toPermHom Z (Z ⧸ S) u x = x} := ⟨g p, smul_coset.2 (k p ▸ (w p).2)⟩
  have i : f.Injective := fun p q h => inj ((label p _ _ (k q) (congrArg Subtype.val h)).symm.trans (e q))
  refine ⟨Nat.card_le_card_of_injective f i, fun le y h => ?_⟩
  have all (x : Z) (y : S) (h : x⁻¹ * u * x = y) : ∃ p, (g p : Z ⧸ S) = x :=
    ((i.bijective_of_nat_card_le le).2 ⟨x, smul_coset.2 (h ▸ y.2)⟩).imp fun _ => congrArg Subtype.val
  obtain ⟨x, h⟩ := conj h
  obtain ⟨p, q⟩ := all x y h
  refine ⟨⟨p, label p x y h q⟩, fun y' z e same => ?_⟩
  have h' : (x * z⁻¹)⁻¹ * u * (x * z⁻¹) = y' := by simp [← e, ← h, mul_assoc]
  obtain ⟨p', q'⟩ := all _ _ h'
  obtain rfl : p = p' := inj (by rw [← label p x y h q, same, label p' _ _ h' q'])
  simpa using QuotientGroup.eq.1 (q.symm.trans q')

theorem HasNumberFields.exists_perm (fields : HasNumberFields Θ) : ∀ᶠ M in covers Θ, ∃ α : M.1 →* Equiv.Perm (F →+* Qbar), IsOpen (α.ker : Set M.1) ∧
    ∀ᶠ x in likely Θ.primes, ∀ u ∈ M.2.act.periods x.2, M.1.pos u = Real.log x.1 → fixed (α u) ≤ Nat.card (Ones F x.1) := by
  obtain ⟨G, h⟩ := fields
  filter_upwards [eventually_le_covers G] with ⟨Z, M⟩ l
  obtain ⟨f, r⟩ := exists_restricts M G l
  obtain ⟨g, e⟩ : ∃ g : Z →ₜ* GalQ, ∀ u, Flow.snd GalQ (f u) = g u := ⟨(Flow.snd GalQ).comp f, fun _ => rfl⟩
  refine ⟨(embPerm F).comp g.1, (isOpen_ker_embPerm F).preimage g.2, ?_⟩
  filter_upwards [h _ ((isOpen_ker_embPerm F).mem_nhds (one_mem _)), tendsto_fst_likely.eventually (fixed_embPerm_le F)] with x ⟨σ, frob, near⟩ le u per p
  exact (congrArg fixed ((embPerm F).eq_iff.2 (e u ▸ near _ (r.periods per) ((r.pos_eq u).trans p)))).trans_le (le σ frob)

theorem HasNumberFields.index_eq (fields : HasNumberFields Θ) (N : Cover Θ Z) (lie : Z.Lie) {S : Subgroup Z} (o : IsOpen (S : Set Z)) {Fr : ℕ → Z}
    (pos : ∀ p, Z.pos (Fr p) = Real.log p) (conj : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u)
    (count : ∀ᶠ p : Nat.Primes in cofinite, Nat.card (Ones F p) ≤ fixed (toPermHom Z (Z ⧸ S) (Fr p))) :
    S.index = Module.finrank ℚ F ∧ ∀ᶠ p : Nat.Primes in cofinite, fixed (toPermHom Z (Z ⧸ S) (Fr p)) ≤ Nat.card (Ones F p) := by
  have := finiteIndex o
  obtain ⟨⟨Z₁, M⟩, l, α, a, le⟩ := ((eventually_le_covers N).and (fields.exists_perm (F := F))).exists
  obtain ⟨f, r⟩ := exists_restricts M N l
  let β := (toPermHom Z (Z ⧸ S)).comp f.1
  have same : ∀ᶠ x in likely Θ.primes, ∀ u ∈ M.act.periods x.2, Z₁.pos u = Real.log x.1 → fixed (β u) = fixed (toPermHom Z (Z ⧸ S) (Fr x.1)) := by
    filter_upwards [conj, period_unique N lie] with x ⟨w, per', k⟩ unique u per p
    obtain rfl := unique _ (r.periods per) w per' (by rw [r.pos_eq, p, pos_of_isConj k, pos])
    exact fixed_isConj (toPermHom Z (Z ⧸ S)) k
  have eq := fixed_eq_of_most M α β a ((isOpen_ker o).preimage f.2) (fun x y => r.surjective.exists.1 (exists_smul_eq Z x y)) <| most_le_likely <| by
    filter_upwards [le, same, tendsto_fst_likely.eventually count] with x le same count u per p
    exact (le u per p).trans (count.trans (same u per p).ge)
  refine ⟨by simpa [NumberField.Embeddings.card, Subgroup.index] using (eq 1).symm, (exists_of_likely ((le.and same).and M.exists_period)).mono ?_⟩
  exact fun p ⟨v, h, u, per, e⟩ => (h.2 u per e).ge.trans ((eq u).ge.trans (h.1 u per e))

theorem LieCode.exists_part {q : Onto F Y} {A : Y → L.Sub Unit} (C : LieCode div q A) (f : Factors Θ.primes div) (fields : HasNumberFields Θ)
    (N : Cover Θ Z) (m : ∀ y, N.field (A y)) (lie : Z.Lie) :
    ∃ P : Part div N, P.S = group N m ∧ ∀ 𝔭 y, N.act (P.Fr 𝔭) (A y) = A (y * q.map (primeClass 𝔭.1)) := by
  have := q.isMulCommutative
  have o := C.isOpen f N m
  have := finiteIndex o
  obtain ⟨a, act⟩ := exists_hom N m C.uniformContinuous.continuous C.faithful
  obtain ⟨-, Fr₀, pos, conj, -⟩ := HasFrobenius.out N lie
  let c (𝔭 : DegOne F) := q.map (primeClass 𝔭.1)
  have inj : c.Injective := fun 𝔭 𝔮 e => Subtype.ext <| by_contra fun ne => one_ne_zero (q.independent C.ker ne (m := 1) (n := 1) (by simpa)).1
  have value {u w} (p : Y.pos w = Z.pos u) (h : ∀ y, N.act u (A y) = A (y * w)) : a ⟨u, w, p, h⟩ = w :=
    (inv_mul_eq_one.1 <| C.faithful _ (by simp [(act _).1, p]) fun y => by rw [← mul_assoc, ← (act _).2, h, inv_mul_cancel_right]).symm
  have good : ∀ᶠ x in likely Θ.primes, ∀ 𝔭 : DegOne F, Selects Θ.primes div x.1 x.2 𝔭 →
      ∃ w : group N m, w.1 ∈ N.act.periods x.2 ∧ IsConj (Fr₀ x.1) w ∧ a w = c 𝔭 := by
    filter_upwards [conj, C.frobenius f N m] with x ⟨u, per, k⟩ h 𝔭 s
    have p : Z.pos u = Real.log (pnorm 𝔭.1) := by rw [pos_of_isConj k, pos, pnorm_eq s.mem]
    exact ⟨⟨u, _⟩, per, k, value (by simp [p]) (h 𝔭 s u per p)⟩
  have some : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : Ones F p, ∃ w : group N m, IsConj (Fr₀ p) w ∧ a w = c 𝔭 := (f.exists_selects good).mono fun p h 𝔭 =>
    let ⟨_, _, s, k⟩ := h _ (mem_primesAbove_of_eq 𝔭.2) ∅ (by simp); (k 𝔭 s).imp fun _ => And.right
  have count := some.mono fun p => card_le_fixed a (inj.comp Subtype.val_injective)
  obtain ⟨index, few⟩ := fields.index_eq N lie o pos conj (count.mono fun _ => And.left)
  replace count := (count.and few).mono fun _ h => h.1.2 h.2
  have (𝔭 : DegOne F) : ∃ w, a w = c 𝔭 ∧ ((∃ w : group N m, IsConj (Fr₀ (pnorm 𝔭.1)) w ∧ a w = c 𝔭) → IsConj (Fr₀ (pnorm 𝔭.1)) w) := by
    by_cases h : ∃ w : group N m, IsConj (Fr₀ (pnorm 𝔭.1)) w ∧ a w = c 𝔭
    · exact h.imp fun _ h => ⟨h.2, fun _ => h.1⟩
    exact (C.surjective f N m (c 𝔭)).elim fun u k => ⟨_, value k.1 k.2, h.elim⟩
  choose Fr cls near using this
  have pos' 𝔭 : Z.pos (Fr 𝔭) = Real.log (pnorm 𝔭.1) := by simp [← (act _).1, cls, c]
  replace near : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : DegOne F, pnorm 𝔭.1 = p → IsConj (Fr₀ p) (Fr 𝔭) :=
    some.mono fun p h 𝔭 e => e ▸ near 𝔭 (by rw [e]; exact h ⟨𝔭, e⟩)
  have same : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : DegOne F, pnorm 𝔭.1 = p → ∀ w : group N m, IsConj (Fr₀ p) w → a w = c 𝔭 → IsConj (Fr 𝔭) w := by
    filter_upwards [near, count] with p near count 𝔭 e w k v
    obtain ⟨g, h⟩ := isConj_iff.1 ((near 𝔭 e).symm.trans k)
    exact isConj_iff.2 ⟨⟨g, (count _ (near 𝔭 e)).2 w g h (by rw [cls, v])⟩, Subtype.ext h⟩
  refine ⟨⟨f, lie, _, o, index, Fr, pos', ?_, ?_, .of_forall fun 𝔭 𝔮 h => inj (by simpa only [cls] using map_eq_of_isConj a h), eventually_degOne.1 ?_⟩, rfl,
    fun 𝔭 y => by rw [(act _).2, cls]⟩
  · filter_upwards [good, tendsto_fst_likely.eventually same] with x h same 𝔭 s
    exact (h 𝔭 s).imp fun w k => ⟨same 𝔭 (pnorm_eq s.mem) w k.2.1 k.2.2, k.1⟩
  · filter_upwards [conj, period_unique N lie, tendsto_fst_likely.eventually (same.and count)] with x ⟨u', per', k⟩ unique ⟨same, count⟩ u per p w l
    obtain rfl := unique u per u' per' (by rw [p, pos_of_isConj k, pos])
    exact (count w (k.trans l)).1.elim fun 𝔭 h => ⟨𝔭, same 𝔭 𝔭.2 w (k.trans l) h⟩
  filter_upwards [near, count] with p near count 𝔭 e g h
  exact (count _ (near 𝔭 e)).2 _ g h.mul_inv_cancel rfl

theorem IdeleCode.exists_lieCode {n} (C : IdeleCode div n) : ∃ (Y : Flow) (q : Onto F Y) (A : _), LieCode div q A ∧ ∀ z, A (q.map z) = C.A z := by
  obtain ⟨Y, q, c, lie, -, f, -, e⟩ := C.isTheta.exists_code (.refl _) <| by
    by_contra! h; simpa using Ideles.pos_of_U (C.faithful (Ideles.real F 1) fun _ => h ..)
  exact ⟨Y, q, _, C.lieCode lie c.uniformContinuous f e, e⟩

theorem LieCode.exists_cover {q : Onto F Y} {A} (C : LieCode div q A) (f : Factors Θ.primes div) (N : Cover Θ Z) (lie : Z.Lie) :
    ∃ (Z' : Flow) (N' : Cover Θ Z'), Z'.Lie ∧ N.field ≤ N'.field ∧ ∀ y, N'.field (A y) :=
  (C.exists_isCode f).elim fun _ h => exists_lie N h.2 lie C.lie C.faithful

end RayClassTheory
