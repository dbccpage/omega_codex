import Gln.GaussianModel.QuaternionForms.Rings.Action.Constructions

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {A A' B D Z κ R R' : Type} [Ring A] [Ring A'] [Ring B] [Ring D] [Ring Z] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 A']
  [MulSemiringAction 𝔖 B] [MulSemiringAction 𝔖 D] [MulSemiringAction 𝔖 Z] [NRing R] [NRing R']
  {α γ δ : Type*} [MulAction 𝔖 α] [MulAction 𝔖 γ] [MulAction 𝔖 δ] {x : α} {z : γ} {w : δ}

namespace Act

theorem mem_closure_apart [Nominal B] {s : Set B} (smul : ∀ g : 𝔖, ∀ b ∈ s, g • b ∈ s) {a} (m : a ∈ Subring.closure s) (h : a ⫫ z) :
    a ∈ Subring.closure {b ∈ s | b ⫫ z} := by
  have : ∀ᶠ S in GaussianFoundations.Site.large, a ∈ Subring.closure {b ∈ s | Lies S b} := by
    clear h
    induction m using Subring.closure_induction with
    | mem b m => obtain ⟨S, c, l⟩ := exists_lies b; exact (GaussianFoundations.Site.eventually_subset c).mono fun _ k => Subring.subset_closure ⟨m, l.mono k⟩
    | zero | one => simp
    | add _ _ _ _ h k => exact (h.and k).mono fun _ h => add_mem h.1 h.2
    | neg _ _ h => simpa using h
    | mul _ _ _ _ h k => exact (h.and k).mono fun _ h => mul_mem h.1 h.2
  obtain ⟨S, c, m⟩ := GaussianFoundations.Site.exists_large this
  obtain ⟨f, l⟩ := exists_frame_of_lies (z := ((↑) : S → Site)) ((lies_iff c).2 fun g k => funext fun s => k s s.2)
  obtain ⟨g, e, k⟩ := h.exists_copy f
  refine e ▸ (Subring.closure_le (t := .comap (MulSemiringAction.toRingHom 𝔖 B g) (.closure {b ∈ s | b ⫫ z}))).2
    (fun b n => Subring.subset_closure ⟨smul g b n.1, ?_⟩) m
  exact k.of fun p k => ((l.of fun _ e => n.2.fixed fun s m => congrFun e ⟨s, m⟩).image g).fixed
    (forall_mem_image.2 (forall_mem_range.2 (Frame.smul_eq_iff.1 k)))

theorem commute_of_generators [Nominal B] {s : Set B} (smul : ∀ g : 𝔖, ∀ b ∈ s, g • b ∈ s) (c : ∀ a ∈ s, ∀ b ∈ s, a ⫫ b → Commute a b) {a b}
    (m : a ∈ Subring.closure s) (n : b ∈ Subring.closure s) (h : a ⫫ b) : Commute a b := by
  have k {a b} (m : a ∈ Subring.closure s) (h : a ⫫ b) (c : ∀ a ∈ s, a ⫫ b → Commute b a) : Commute b a :=
    (Subring.closure_le (t := .centralizer {b})).2 (fun a m _ e => e ▸ c a m.1 m.2) (mem_closure_apart smul m h) b rfl
  exact k n h.symm fun b n h => (k m h.symm fun a m h => c b n a m h.symm).symm

variable (B) in
structure Family where
  f : Frame
  s : Set B
  e : B
  lies : Lies (range f) e
  mem : e ∈ s
  unit : ∀ b ∈ s, e * b = b ∧ b * e = b
  smul : ∀ g : 𝔖, g • f = f → ∀ b ∈ s, g • b ∈ s
  comm : ∀ S, ∀ a ∈ s, ∀ b ∈ s, Lies (range f ∪ S) a → Lies (range f ∪ Sᶜ) b → Commute a b

namespace Family
variable (H : Family B) {g : 𝔖}

theorem exists_twist (f : Frame) : ∃ (b : Site ↪ Site) (t : 𝔖 →* 𝔖), range b = (range f)ᶜ ∧ (∀ g s, t g (b s) = b (g s)) ∧ (∀ g n, t g (f n) = f n) ∧
    ∀ g : 𝔖, (∀ n, g (f n) = f n) → ∃ h, t h = g := by
  classical
  obtain ⟨b⟩ : Nonempty (Site ≃ {s // s ∉ range f}) :=
    Cardinal.eq.1 (Cardinal.mk_compl_of_infinite _ ((countable_range f).le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  have fix (g : 𝔖) (n) : g.extendDomain b (f n) = f n := g.extendDomain_apply_not_subtype b (by simp)
  refine ⟨b.asEmbedding, Equiv.Perm.extendDomainHom b, b.asEmbedding_range, fun g => g.extendDomain_apply_image b, fix, fun g k => ?_⟩
  refine ⟨b.symm.permCongr (g.subtypePerm fun s => by have := g.injective; grind), Equiv.ext fun s => ?_⟩
  by_cases m : s ∈ range f
  · obtain ⟨n, rfl⟩ := m; exact (fix _ n).trans (k n).symm
  · exact (Equiv.Perm.extendDomain_apply_subtype _ b m).trans (by simp)

def out : Site ↪ Site := (exists_twist H.f).choose
def twist : 𝔖 →* 𝔖 := (exists_twist H.f).choose_spec.choose

theorem range_out : range H.out = (range H.f)ᶜ := (exists_twist H.f).choose_spec.choose_spec.1
@[simp] theorem twist_out (g s) : H.twist g (H.out s) = H.out (g s) := (exists_twist H.f).choose_spec.choose_spec.2.1 g s
@[simp] theorem twist_frame (g n) : H.twist g (H.f n) = H.f n := (exists_twist H.f).choose_spec.choose_spec.2.2.1 g n
theorem twist_smul (g) : H.twist g • H.f = H.f := Frame.smul_eq_iff.2 (H.twist_frame g)
theorem cases (s) : s ∈ range H.f ∨ s ∈ range H.out := by rw [range_out]; exact em _

theorem smul_mem (k : g • H.f = H.f) {b} (m : b ∈ NonUnitalSubring.closure H.s) : g • b ∈ NonUnitalSubring.closure H.s := by
  induction m using NonUnitalSubring.closure_induction with
  | mem b m => exact NonUnitalSubring.subset_closure (H.smul g k b m)
  | _ => simp [*, add_mem, mul_mem]

theorem unit_closure {b} (m : b ∈ NonUnitalSubring.closure H.s) : H.e * b = b ∧ b * H.e = b := by
  induction m using NonUnitalSubring.closure_induction with
  | mem b m => exact H.unit b m
  | mul _ _ _ _ h k => exact ⟨by rw [← mul_assoc, h.1], by rw [mul_assoc, k.2]⟩
  | _ => simp [*, add_mul, mul_add]

def Hull : Type := NonUnitalSubring.closure H.s

instance : Ring H.Hull where
  __ := (inferInstance : NonUnitalRing (NonUnitalSubring.closure H.s))
  one := ⟨H.e, NonUnitalSubring.subset_closure H.mem⟩
  one_mul b := Subtype.ext (H.unit_closure b.2).1
  mul_one b := Subtype.ext (H.unit_closure b.2).2

def val : H.Hull →ₙ+* B := ⟨⟨(·.1), fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

instance : SMul 𝔖 H.Hull := ⟨fun g b => ⟨H.twist g • b.1, H.smul_mem (H.twist_smul g) b.2⟩⟩

theorem injective : Injective H.val := Subtype.val_injective
theorem exists_val {b} (m : b ∈ H.s) : ∃ q, H.val q = b := ⟨⟨b, NonUnitalSubring.subset_closure m⟩, rfl⟩
@[simp] theorem val_one : H.val 1 = H.e := rfl
@[simp] theorem val_smul (q) : H.val (g • q) = H.twist g • H.val q := rfl

instance : MulSemiringAction 𝔖 H.Hull where
  one_smul _ := H.injective (by simp)
  mul_smul _ _ _ := H.injective (by simp [mul_smul])
  smul_zero _ := H.injective (by simp)
  smul_add _ _ _ := H.injective (by simp)
  smul_one _ := H.injective (H.lies.fixed (by simp))
  smul_mul _ _ _ := H.injective (by simp)

theorem lies_val {S q} (l : Lies S q) : Lies (range H.f ∪ H.out '' S) (H.val q) := by
  obtain ⟨T, t, c, l⟩ := l
  refine ⟨range H.f ∪ H.out '' T, by gcongr, (countable_range _).union (c.image _), fun g k => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ h, H.twist h = g := (exists_twist H.f).choose_spec.choose_spec.2.2.2 g fun n => k _ (by simp)
  rw [← val_smul, l g fun s m => by simpa using k _ (.inr (mem_image_of_mem _ m))]

theorem mem_closure (q : H.Hull) : q ∈ Subring.closure (H.val ⁻¹' H.s) := by
  obtain ⟨b, m⟩ := q
  induction m using NonUnitalSubring.closure_induction with
  | mem b m => exact Subring.subset_closure m
  | zero => exact Subring.zero_mem _
  | add _ _ _ _ h k => exact Subring.add_mem _ h k
  | neg _ _ h => exact Subring.neg_mem _ h
  | mul _ _ _ _ h k => exact Subring.mul_mem _ h k

variable [Nominal B]

instance : Nominal H.Hull := ⟨fun q => by
  obtain ⟨S, c, l⟩ := exists_lies (H.val q)
  refine ⟨H.out ⁻¹' S, subset_univ _, c.preimage H.out.injective, fun g k => H.injective (l.fixed fun s m => ?_)⟩
  obtain ⟨n, rfl⟩ | ⟨s, rfl⟩ := H.cases s
  exacts [by simp, by simp [k s m]]⟩

instance : NRing H.Hull where
  lies := Nominal.lies
  commute := commute_of_generators (s := H.val ⁻¹' H.s) (fun g _ => H.smul _ (H.twist_smul g) _)
    (fun _ m _ n ⟨_, k, l⟩ => .of_map H.injective (H.comm _ _ m _ n (H.lies_val k)
      ((H.lies_val l).mono (union_subset_union_right _ (image_compl_subset H.out.injective))))) (H.mem_closure _) (H.mem_closure _)

theorem exists_act (h : H.f ⫫ z) : ∃ (χ : Act H.Hull B) (p : Frame) (j : Site ↪ Site), χ ⫫ z ∧ (∀ n, j (H.f n) = H.f n) ∧
    (∀ s ∉ range p, j (H.out s) = s) ∧ ∀ q, χ q = move j (H.val q) := by
  obtain ⟨p, j, h, s, off, fix, c⟩ := exists_shift h
  obtain ⟨i, a, b⟩ : ∃ i : Site → Site, (∀ s, i (H.out s) = j s) ∧ ∀ n, i (H.f n) = H.f n :=
    ⟨extend H.out j id, H.out.injective.extend_apply _ _, fun n => extend_apply' _ _ _ fun m => H.range_out.le m ⟨n, rfl⟩⟩
  lift i to Site ↪ Site
  · intro s t
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := H.cases s <;> obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := H.cases t <;> simp [a, b] <;> grind
  have e (g : 𝔖) (k : g • p = p) (q) : moveHom i (H.val (g • q)) = g • moveHom i (H.val q) := move_smul i (fun t => by
    have k := forall_mem_range (p := fun s => g s = s).2 (Frame.smul_eq_iff.1 k)
    obtain ⟨n, rfl⟩ | ⟨t, rfl⟩ := H.cases t
    exacts [by simp [b, k _ (s ⟨n, rfl⟩)], by simp [a, c g k]]) _
  exact ⟨of p (fun q => moveHom i (H.val q)) (by simp [-moveHom_apply]) (by simp [-moveHom_apply]) e, p, i, h.of fun g k => smul_eq_iff.2 (e g k), b,
    fun s m => (a s).trans (fix s m), fun _ => rfl⟩

end Family

theorem move_move [Nominal α] (i j : Site ↪ Site) : move j (move i x) = move (i.trans j) x := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend c i.injective.injOn
  obtain ⟨h, k⟩ := GaussianFoundations.Site.exists_extend (c.image g) j.injective.injOn
  rw [move_eq i l e, move_eq j (l.image g) k, move_eq (g := h * g) _ l fun s m => by simp [k _ (mem_image_of_mem g m), ← e s m], mul_smul]

variable {e : B}

theorem exists_ring [Nominal B] {f : Frame} {s : Set B} (h : f ⫫ z) (l : Lies (range f) e) (m : e ∈ s) (unit : ∀ b ∈ s, e * b = b ∧ b * e = b)
    (smul : ∀ g : 𝔖, g • f = f → ∀ b ∈ s, g • b ∈ s)
    (comm : ∀ S, ∀ a ∈ s, ∀ b ∈ s, Lies (range f ∪ S) a → Lies (range f ∪ Sᶜ) b → Commute a b) :
    ∃ (Q : Type) (_ : NRing Q) (χ : Act Q B), χ ⫫ z ∧ χ 1 = e ∧ Injective χ ∧ (∀ q, q ⫫ χ → q ⫫ f → χ q ∈ NonUnitalSubring.closure s) ∧
      (∀ b ∈ s, ∃ (q : Q) (g : 𝔖), g • f = f ∧ q ⫫ χ ∧ q ⫫ f ∧ χ q = g • b ∧ (Lies (range f) b → ∀ g : 𝔖, g • q = q)) ∧
      ∀ (R : Type) [NRing R] (ρ : Act R B), Lies (range f) ρ → ρ 1 = e → (∀ a, a ⫫ f → ρ a ∈ s) → ∃ φ : R →ᵣ Q, (χ.comp φ.toAct).Agrees ρ := by
  obtain ⟨H, rfl, rfl, rfl⟩ : ∃ H : Family B, H.f = f ∧ H.s = s ∧ H.e = e := ⟨⟨f, s, e, l, m, unit, smul, comm⟩, rfl, rfl, rfl⟩
  obtain ⟨χ, p, j, h, fix, out, c⟩ := H.exists_act h
  replace fix : ∀ s ∈ range H.f, j s = s := forall_mem_range.2 fix
  have copy (q) : ∃ g : 𝔖, g • H.f = H.f ∧ χ q = g • H.val q := by
    simpa [c, move_eq_self j H.f.lies fix, eq_comm] using exists_move_eq j (H.f, H.val q)
  refine ⟨H.Hull, inferInstance, χ, h, (c 1).trans (move_eq_self j l fix), fun _ _ k => H.injective (move_injective j (by simpa only [c] using k)),
    fun q _ _ => ?_, fun b m => ?_, fun R _ ρ l o m => ?_⟩
  · obtain ⟨g, k, e⟩ := copy q; exact e ▸ H.smul_mem k q.2
  · obtain ⟨q, rfl⟩ := H.exists_val m
    obtain ⟨t, a⟩ := exists_apart_copy q (χ, H.f)
    obtain ⟨g, k, e⟩ := copy (t • q)
    refine ⟨t • q, g * H.twist t, by rw [mul_smul, H.twist_smul, k], (apart_prod.1 a).1, (apart_prod.1 a).2, by simp [e, mul_smul], fun l => ?_⟩
    simp only [show ∀ g : 𝔖, g • q = q from fun _ => H.injective (l.fixed (by simp)), implies_true]
  choose F k using fun a : R => H.exists_val (m (moveHom H.out a) (apart_frame_iff.2 (by simpa [H.range_out] using lies_move H.out (Nominal.lies a))))
  refine ⟨⟨.mk' ⟨⟨F, H.injective (by rw [k, _root_.map_one, o]; rfl)⟩, fun _ _ => H.injective (by simp [-moveHom_apply, k])⟩
    fun _ _ => H.injective (by simp [-moveHom_apply, k]), fun g a => H.injective ?_⟩, agrees_of_apart p fun a d => (c (F a)).trans ?_⟩
  · change H.val (F _) = H.val (g • F _)
    rw [H.val_smul, k, k, ← smul_eq_iff.1 (l.fixed (by simp))]; exact congrArg ρ (move_smul _ (by simp) a)
  · rw [k, ← map_move₂ j (fun (ρ : Act R B) a => ρ a) (by simp), move_eq_self j l fix, moveHom_apply, move_move, move_eq_self (H.out.trans j) (apart_frame_iff.1 d) out]

theorem Commutes.of_lies [Nominal A] [Nominal A'] {ρ : Act A B} {τ : Act A' B} (c : ρ.Commutes τ) {f : Frame} (k : Lies (range f) ρ) (l : Lies (range f) τ)
    {a b S} (p : a ⫫ f) (q : b ⫫ f) (m : Lies (range f ∪ S) (ρ a)) (n : Lies (range f ∪ Sᶜ) (τ b)) : Commute (ρ a) (τ b) := by
  obtain ⟨T, t, d, n⟩ := n.exists_countable
  obtain ⟨g, e, u⟩ := Lies.exists_copy (T := T \ range f) (lies_pair (f.lies.mono (by grind)) (m.mono (by grind (ematch := 12)))) (d.mono (by grind)) (Nominal.lies a)
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  replace p : g • a ⫫ f := by simpa only [e] using p.smul g
  obtain ⟨h, i, w⟩ := ((lies_pair (f.lies.mono subset_union_left) (n.mono subset_union_right)).apart (u.inter (apart_frame_iff.1 p)) (by grind (ematch := 12))).exists_copy b
  obtain ⟨i, i'⟩ := Prod.mk.inj i
  replace q : h • b ⫫ f := by simpa only [i] using q.smul h
  have := c w.symm (k.of_frame p) (l.of_frame p) (k.of_frame q) (l.of_frame q)
  rwa [smul_eq_iff.1 (k.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))), smul_eq_iff.1 (l.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 i))), e', i'] at this

variable (B) in
structure Acting : Type 1 where
  {R : Type}
  [ring : NRing R]
  ρ : Act R B

attribute [instance] Acting.ring

theorem exists_joint_set [Nominal B] {s : Set (Acting B)} (n : s.Nonempty) {f : Frame} (h : f ⫫ z) (l : ∀ x ∈ s, Lies (range f) x.ρ ∧ x.ρ 1 = e)
    (c : ∀ x ∈ s, ∀ y ∈ s, x.ρ.Commutes y.ρ) :
    ∃ (Q : Type) (_ : NRing Q) (χ : Act Q B), χ ⫫ z ∧ Injective χ ∧ ∀ x ∈ s, ∃ φ : x.R →ᵣ Q, (χ.comp φ.toAct).Agrees x.ρ := by
  obtain ⟨x, m⟩ := n
  obtain ⟨Q, _, χ, a, -, i, -, -, k⟩ := exists_ring (e := e) (s := {b | ∃ x ∈ s, ∃ a, a ⫫ f ∧ x.ρ a = b}) h ((l x m).2 ▸ lies_apply (l x m).1 lies_one)
    ⟨x, m, 1, one_apart, (l x m).2⟩ (by rintro _ ⟨x, m, a, -, rfl⟩; simp [← (l x m).2])
    (by rintro g k _ ⟨x, m, a, p, rfl⟩; exact ⟨x, m, g • a, k ▸ p.smul g, smul_eq_iff.1 ((l x m).1.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 k))) a⟩)
    (by rintro S _ ⟨x, m, a, p, rfl⟩ _ ⟨y, n, b, q, rfl⟩; exact (c x m y n).of_lies (l x m).1 (l y n).1 p q)
  exact ⟨Q, _, χ, a, i, fun x m => k _ _ (l x m).1 (l x m).2 fun a p => ⟨x, m, a, p, rfl⟩⟩

theorem exists_joint [Nominal B] {ι : Type} {R : ι → Type} [∀ i, NRing (R i)] (ρ₀ : Act R' B) (ρ : ∀ i, Act (R i) B) (o : ∀ i, ρ i 1 = ρ₀ 1)
    (c₀ : ∀ i, ρ₀.Commutes (ρ i)) (c : ∀ i j, (ρ i).Commutes (ρ j)) (h₀ : ρ₀ ⫫ z) (h : ρ ⫫ z) :
    ∃ (Q : Type) (_ : NRing Q) (χ : Act Q B) (φ₀ : R' →ᵣ Q) (φ : ∀ i, R i →ᵣ Q), χ ⫫ z ∧ Injective χ ∧ (χ.comp φ₀.toAct).Agrees ρ₀ ∧
      ∀ i, (χ.comp (φ i).toAct).Agrees (ρ i) := by
  obtain ⟨f, h, l⟩ := (h₀.prod h).exists_frame
  obtain ⟨Q, _, χ, a, i, k⟩ := exists_joint_set (e := ρ₀ 1) (insert_nonempty ⟨ρ₀⟩ (range fun i => ⟨ρ i⟩)) h
    (forall_mem_insert.2 ⟨⟨(lies_prod.1 l).1, rfl⟩, forall_mem_range.2 fun i => ⟨l.of fun _ e => congrArg (·.2 i) e, o i⟩⟩)
    (by simp only [forall_mem_insert, forall_mem_range]; exact ⟨⟨commutes_self _, c₀⟩, fun i => ⟨(c₀ i).symm, c i⟩⟩)
  obtain ⟨φ₀, e⟩ := k _ (mem_insert ..)
  choose φ k using fun i => k _ (.inr ⟨i, rfl⟩)
  exact ⟨Q, _, χ, φ₀, φ, a, i, e, k⟩

theorem exists_joint₂ [Nominal B] (ρ : Act R B) (τ : Act R' B) (o : τ 1 = ρ 1) (c : ρ.Commutes τ) (h : ρ ⫫ z) (k : τ ⫫ z) :
    ∃ (Q : Type) (_ : NRing Q) (χ : Act Q B) (φ : R →ᵣ Q) (ψ : R' →ᵣ Q), χ ⫫ z ∧ Injective χ ∧ (χ.comp φ.toAct).Agrees ρ ∧
      (χ.comp ψ.toAct).Agrees τ :=
  let ⟨Q, _, χ, φ, ψ, a, i, e, f⟩ := exists_joint ρ (fun _ : Unit => τ) (fun _ => o) (fun _ => c) (by simp) h (k.of fun _ e => funext fun _ => e)
  ⟨Q, _, χ, φ, ψ (), a, i, e, f ()⟩

end Act
end QuaternionForms
