import Gln.GaussianModel.Varieties.Fibre.FormalJets.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset Jets
open CategoryTheory hiding Mod

variable {A I ι : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {S : Blocks} {X : Variety A} [e : Embedded X S]

section
variable {E F G : X.Mod}

theorem nice_pi [Finite ι] {F : ι → X.Mod} (h : ∀ i, Nice (F i)) : Nice (Mod.pi F) := have := (h · |>.finite)
  { good v := Mod.good_pi.2 (h · |>.good v), flat c m n z := funext fun i => (h i).flat c (Mod.mem_pi.1 m i) n congr($z i) }

theorem Seq.of (a : Nice E) (b : Nice F) (c : Nice G) (i : E ⟶ F) (π : F ⟶ G) (z : ∀ m, π (i m) = 0) (s : X.ShortExact i.hom π.hom) : Seq E F G :=
  ⟨a, b, c, i, π, a.good, b.good, c.good, z, s⟩

theorem seq_pi {α β : Type} [Finite α] [Finite β] [Finite ι] (σ : α ⊕ β ≃ ι) {F : ι → X.Mod} (h : ∀ i, Nice (F i)) :
    Seq (.pi fun a => F (σ (.inl a))) (.pi F) (.pi fun b => F (σ (.inr b))) := by
  classical
  have := Fintype.ofFinite α
  let i := Mod.piDesc fun a => Mod.piIncl F (σ (.inl a))
  have l (m a) : i m (σ (.inl a)) = m a := by rw [piDesc_apply, Finset.sum_apply, Fintype.sum_eq_single a fun b n => by simp [n.symm]]; simp
  have r (m b) : i m (σ (.inr b)) = 0 := by rw [piDesc_apply, Finset.sum_apply]; simp
  refine .of (nice_pi fun _ => h _) (nice_pi h) (nice_pi fun _ => h _) i (Mod.piLift fun _ => Mod.piProj F _) (funext <| r ·) <|
    .of_exact (fun m n z => funext fun a => by rw [← l m, z, l]) (fun m => ⟨fun z => ⟨fun _ => m _, funext <| σ.surjective.forall.2 <| Sum.rec (l _) fun b => (r _ b).trans congr($z.symm b)⟩,
      fun ⟨n, z⟩ => z ▸ funext (r n)⟩) fun m => ⟨σ.piCongrLeft (F ·) (Sum.rec 0 m), funext fun _ => σ.piCongrLeft_apply_apply (F ·) ..⟩

theorem seq_cycles {C : ι → X.Mod} (s : ι → ι) (d : ∀ a b, C a ⟶ C b) (inv : Involutive s) (h : ∀ a, Nice (C a)) (z : ∀ a b, s a = b → ∀ m, d b a (d a b m) = 0)
    (ex : ∀ a b, s a = b → ∀ g ∈ e.cone, ∀ m ∈ (C b).deg g, d b a m = 0 → ∃ n, d a b n = m) {a b} (eq : s a = b) : Seq (Mod.ker (d a b)) (C a) (Mod.ker (d b a)) := by
  have step (a b) (eq : s a = b) : ∃ π : C a ⟶ Mod.ker (d b a), X.ShortExact ((C a).incl (d a b).hom.ker).hom π.hom ∧ (∀ m : Mod.ker (d a b), π m.1 = 0) ∧
      ∀ g ∈ e.cone, ∀ m ∈ (Mod.ker (d b a)).deg g, ∃ n, π n = m := by
    let π := Mod.lift (d a b) (d b a).hom.ker (z a b eq)
    have onto (g c m) (k : m ∈ (Mod.ker (d b a)).deg g) : ∃ n, π n = m := (ex a b eq g c m.1 k m.2).imp fun _ => Subtype.ext
    exact ⟨π, .of_on (.of_injective Subtype.val_injective) (.of_exact fun m => Subtype.ext_iff.trans ((d a b).hom.exact_subtype_ker_map m))
      (e.surjOn_of_cone (g := 0) π fun g c => onto g (by simpa using c)), (Subtype.ext ·.2), onto⟩
  obtain ⟨r, good⟩ := exists_good_of_resolved X
  have nice (a b) (eq : s a = b) : Nice (Mod.ker (d b a)) := have := (h b).finite
    { good v := good (fun _ E => ∃ a b, s a = b ∧ Mod.ker (d b a) = E) _ (by
        rintro - _ ⟨a, b, eq, rfl⟩
        obtain ⟨π, x, z, onto⟩ := step a b eq
        exact ⟨_, _, _, π, ⟨b, a, eq ▸ inv a, rfl⟩, (h a).good v, x, z, onto _ (by simp)⟩) _ ⟨a, b, eq, rfl⟩
      flat c m n z := Subtype.ext ((h b).flat c m n congr(($z).1)) }
  obtain ⟨π, x, z, -⟩ := step a b eq
  exact .of (nice b a (eq ▸ inv a)) (h a) (nice a b eq) _ π z x

variable {σ : Type} [Fintype σ] [LinearOrder σ] (x : X.System σ)

variable (E) in
abbrev total : X.Mod := .pi fun T : Finset σ => E.twist (#T • x.deg)

variable (E) in
def totalD : total E x ⟶ total E x := ⟨Koszul.d (M := E) x.val, fun m => Mod.mem_pi.2 fun T => sum_mem (t := T) fun j k =>
  zsmul_mem (E.smul_mem' (x.mem j) (Mod.mem_pi.1 m (T.erase j)) (by rw [← card_erase_add_one k]; module)) _⟩

theorem Nice.exists_total (h : Nice E) (c : x.deg ∈ e.cone) {g m} (k : g ∈ e.cone) (hm : m ∈ (total E x).deg g) (z : totalD E x m = 0) : ∃ n, totalD E x n = m :=
  (exists_koszul x (fun n => h.at (add_mem k (nsmul_mem c n))) (Mod.mem_pi.1 hm) z).imp fun _ => And.right

theorem Nice.seq_total (h : Nice E) (c : x.deg ∈ e.cone) : Seq (Mod.ker (totalD E x)) (total E x) (Mod.ker (totalD E x)) :=
  seq_cycles (a := ()) id (fun _ _ => totalD E x) (fun _ => rfl) (fun _ => nice_pi fun _ => h.twist (nsmul_mem c _)) (fun _ _ _ => Koszul.d_d (M := E) x.val)
    (fun _ _ _ _ k _ => h.exists_total x c k) rfl

theorem Nice.seq_parity (h : Nice E) (c : x.deg ∈ e.cone) : ∃ Z : Bool → X.Mod, ∀ b, Seq (Z b) (.pi fun T : {T : Finset σ // (#T).bodd = b} => E.twist (#T.1 • x.deg)) (Z !b) := by
  let C (b) := Mod.pi fun T : {T : Finset σ // (#T).bodd = b} => E.twist (#T.1 • x.deg)
  let r (b) : total E x ⟶ C b := Mod.piLift fun T => Mod.piProj _ T.1
  obtain ⟨i, val⟩ : ∃ i : ∀ b, C b ⟶ total E x, ∀ b m T, i b m T = if h : (#T).bodd = b then m ⟨T, h⟩ else 0 :=
    ⟨fun b => Mod.piLift fun T => if h : (#T).bodd = b then Mod.piProj (fun T : {T : Finset σ // (#T).bodd = b} => E.twist (#T.1 • x.deg)) ⟨T, h⟩ else 0, fun b m T => by
      change (dite _ _ _ : C b ⟶ _) m = _; split_ifs <;> rfl⟩
  have ri (b m) : r b (i b m) = m := funext fun T => (val ..).trans (by simp [T.2])
  have comm (a b) (eq : (!a) = b) (m) : i b (r b (totalD E x m)) = totalD E x (i a (r a m)) := funext fun T => by
    have (j) (k : j ∈ T) : (#(T.erase j)).bodd = a ↔ (#T).bodd = b := by rw [← card_erase_add_one k, Nat.bodd_succ, ← eq, Bool.not_inj_iff]
    rw [val]; split_ifs with k
    · exact sum_congr rfl fun j n => congrArg _ (congrArg _ ((val a (r a m) (T.erase j)).trans (by simp only [(this j n).2 k, dite_true]; rfl)).symm)
    · exact (sum_eq_zero fun j n => smul_eq_zero_of_right _ (smul_eq_zero_of_right _ ((val a (r a m) (T.erase j)).trans (by simp only [(this j n).not.2 k, dite_false])))).symm
  have {a b} eq := seq_cycles (a := a) (b := b) not (fun a b => i a ≫ totalD E x ≫ r b) Bool.not_not (fun _ => nice_pi fun _ => h.twist (nsmul_mem c _))
    (fun a b eq m => show r a (totalD E x (i b (r b (totalD E x (i a m))))) = 0 by rw [comm a b eq]; exact (congrArg (r a) (Koszul.d_d (M := E) x.val _)).trans (map_zero _))
    (fun a b eq g k m hm z => by
      obtain ⟨n, z⟩ := h.exists_total x c k ((i b).map_mem hm) (by rw [← ri b m, ← comm b a (by simp [← eq])]; exact (congrArg (i a) z).trans (map_zero _))
      exact ⟨r a n, show r b (totalD E x (i a (r a n))) = m by rw [← comm a b eq, z, ri, ri]⟩) eq
  exact ⟨fun b => Mod.ker (i b ≫ totalD E x ≫ r !b), Bool.rec (this rfl) (this rfl)⟩

theorem Seq.finrank (s : Seq E F G) {g} (c : g ∈ e.cone) : finrank A (E.deg g) ≤ finrank A (F.deg g) ∧ finrank A (G.deg g) ≤ finrank A (F.deg g) := by
  obtain ⟨-, ⟨_, -, -⟩, -, i, π, s⟩ := s
  exact ⟨(i.part g).finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 fun m z => Subtype.ext ((s.exactAt c).inj _ m.2 congr(($z).1))),
    (π.part g).finrank_le_finrank_of_surjective fun m => have ⟨n, k, z⟩ := Mod.exists_preimage π m.2 ((s.exactAt c).onto _ m.2); ⟨⟨n, k⟩, Subtype.ext z⟩⟩

theorem finrank_deg_pi [Fintype ι] {F : ι → X.Mod} (h : ∀ i, Nice (F i)) {g} (c : g ∈ e.cone) : finrank A ((Mod.pi F).deg g) = ∑ i, finrank A ((F i).deg g) :=
  have := (h · |>.free c |>.1); have := (h · |>.free c |>.2)
  (LinearEquiv.finrank_eq ⟨⟨⟨fun m i => ⟨m.1 i, Mod.mem_pi.1 m.2 i⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun m => ⟨(m · |>.1), Mod.mem_pi.2 (m · |>.2)⟩,
    fun _ => rfl, fun _ => rfl⟩).trans (finrank_pi_fintype A (M := fun i => (F i).deg g))

end

variable {p : I → ℕ} {W W' : I → ℝ} {E F G : I → X.Mod} {h : I → S.ι → ℕ}

variable (p W E) in
structure Big : Prop where
  nice (i) : Nice (E i)
  le (c : ℕ) : ∃ C : ℝ, ∀ i v, (∀ k, v k ≤ c * p i) → finrank A ((E i).deg (e.unit v)) ≤ C * W i

theorem Big.seq (b : Big p W F) (s : ∀ i, Seq (E i) (F i) (G i)) : Big p W E ∧ Big p W G :=
  ⟨⟨(s · |>.left), fun c => (b.le c).imp fun _ h i v l => le_trans (mod_cast ((s i).finrank (e.unit_mem_cone v)).1) (h i v l)⟩,
    (s · |>.right), fun c => (b.le c).imp fun _ h i v l => le_trans (mod_cast ((s i).finrank (e.unit_mem_cone v)).2) (h i v l)⟩

variable (p) in
def Slow (g : I → X.G) : Prop := ∃ c : ℕ, ∀ i, ∃ v, e.unit v = g i ∧ ∀ k, v k ≤ c * p i

theorem Slow.add {f g : I → X.G} : Slow p f → Slow p g → Slow p fun i => f i + g i := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun i =>
  have ⟨v, x, l⟩ := a i; have ⟨w, y, m⟩ := b i; ⟨v + w, by rw [e.unit_plus, x, y], fun k => add_mul c d _ ▸ add_le_add (l k) (m k)⟩⟩

theorem Slow.smul {g : I → X.G} (n : ℕ) : Slow p g → Slow p (n • g ·) := fun ⟨c, a⟩ => ⟨n * c, fun i =>
  have ⟨v, x, l⟩ := a i; ⟨n • v, by rw [e.unit_times, x], fun k => mul_assoc n c _ ▸ Nat.mul_le_mul_left n (l k)⟩⟩

theorem slow_prime (v) : Slow p (p · • e.unit v) := (Finite.exists_le v).imp fun _ l i => ⟨p i • v, e.unit_times .., fun k => (mul_comm ..).trans_le (Nat.mul_le_mul_right _ (l k))⟩

theorem Slow.cone {g : I → X.G} (s : Slow p g) (i) : g i ∈ e.cone := (s.choose_spec i).imp fun _ => And.left

theorem Big.twist (b : Big p W E) {g : I → X.G} (s : Slow p g) : Big p W fun i => (E i).twist (g i) := ⟨fun i => (b.nice i).twist (s.cone i), fun c =>
  have ⟨d, s⟩ := s
  (b.le (c + d)).imp fun _ h i v l => by
    obtain ⟨w, z, k⟩ := s i
    have := h i (v + w) fun j => add_mul c d _ ▸ add_le_add (l j) (k j)
    rwa [e.unit_plus, z] at this⟩

theorem Big.pi [Finite ι] {E : ι → I → X.Mod} (b : ∀ j, Big p W (E j)) : Big p W fun i => .pi (E · i) := ⟨fun i => nice_pi (b · |>.nice i), fun c => by
  have := Fintype.ofFinite ι
  choose C h using (b · |>.le c)
  exact ⟨∑ j, C j, fun i v l => by rw [finrank_deg_pi (b · |>.nice i) (e.unit_mem_cone v), sum_mul, Nat.cast_sum]; exact sum_le_sum fun j _ => h j i v l⟩⟩

theorem Big.copies (b : Big p W E) {ι : I → Type} [∀ i, Fintype (ι i)] {V : I → ℝ} {C : ℝ} (l : ∀ i, Fintype.card (ι i) ≤ C * V i) (eq : ∀ i, W' i = W i * V i) :
    Big p W' fun i => .pi fun _ : ι i => E i := ⟨(b.nice · |>.pi _), fun c => have ⟨D, h⟩ := b.le c; ⟨C * D, fun i v k => by
  rw [finrank_deg_pi (fun _ => b.nice i) (e.unit_mem_cone v), sum_const, smul_eq_mul, Nat.cast_mul, eq]
  exact (mul_le_mul (l i) (h i v k) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (l i))).trans_eq (by ring)⟩⟩

variable {B : Type*} [AddCommGroup B] {μ : (I → X.Mod) → B}

variable (p W μ) in
def Sums : Prop := ∀ ⦃E F G : I → X.Mod⦄, Big p W F → (∀ i, Seq (E i) (F i) (G i)) → μ F = μ E + μ G

namespace Sums
variable (H : Sums p W μ)
include H

theorem congr (a : Big p W E) (b : Big p W F) (f : ∀ i, ∃ f : E i ⟶ F i, X.IsoOn .univ f.hom) : μ E = μ F := by
  have {F} (b : Big p W F) (f : ∀ i, ∃ f : E i ⟶ F i, X.IsoOn .univ f.hom) : μ F = μ E + μ fun _ => .pi fun _ : Empty => X.O := H b fun i => have ⟨f, h⟩ := f i
    .of (a.nice i) (b.nice i) (nice_pi nofun) f 0 (fun _ => rfl) (.of_on h.inj ((exactOn_zero_right _).2 h.surj) (.of_surjective fun _ => ⟨0, funext nofun⟩))
  exact (this a fun _ => ⟨𝟙 _, .of_bijective bijective_id⟩).trans (this b f).symm

theorem iso (a : Big p W E) (b : Big p W F) (f : ∀ i, E i ≅ F i) : μ E = μ F := H.congr a b fun i => ⟨(f i).hom, .of_bijective (Mod.equiv (f i)).bijective⟩

theorem pi [Fintype ι] {E : ι → I → X.Mod} (b : ∀ j, Big p W (E j)) : μ (fun i => .pi (E · i)) = ∑ j, μ (E j) := by
  induction h : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 h
    have n := (Big.pi b).nice
    simpa using H (.pi b) fun i => .of (n i) (n i) (n i) 0 0 (fun _ => rfl)
      (.of_exact (fun _ _ _ => funext isEmptyElim) (fun _ => iff_of_true rfl ⟨0, funext isEmptyElim⟩) fun _ => ⟨0, funext isEmptyElim⟩)
  | succ n ih =>
    have σ : Fin n ⊕ Unit ≃ ι := Fintype.equivOfCardEq (by simp [h])
    rw [H (.pi b) fun i => seq_pi σ (b · |>.nice i), ih (fun _ => b _) (Fintype.card_fin n), ← σ.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    exact congrArg _ (H.congr (.pi fun _ => b _) (b _) fun _ => ⟨Mod.piProj _ (), .of_bijective ⟨fun _ _ z => funext fun _ => z, fun m => ⟨fun _ => m, rfl⟩⟩⟩)

theorem poly (b : Big p W E) (s : Slow p (e.unit <| h ·)) : (fwdDiff 1)^[S.width + 1] (fun n : ℕ => μ fun i => (E i).twist (n • e.unit (h i))) = 0 := funext fun n => by
  choose Z seq using fun i => ((b.twist (s.smul n)).nice i).seq_parity (e.axes (h i)) (s.cone i)
  have (c : _) := (H.pi fun T : {T : Finset (Fin (S.width + 1)) // (#T).bodd = c} => (b.twist (s.smul n)).twist (s.smul #T.1)).symm.trans
    (H (.pi fun T => (b.twist (s.smul n)).twist (s.smul #T.1)) (seq · c))
  replace := sub_eq_zero.2 ((this false).trans ((add_comm ..).trans (this true).symm))
  have tw (k : ℕ) := H.iso ((b.twist (s.smul n)).twist (s.smul k)) (b.twist (s.smul (n + k))) fun i =>
    Mod.isoOf _ _ (.refl _ _) fun _ _ m => (E i).mem_of_eq m (by module)
  simp only [tw] at this
  rw [fwdDiff_iter_eq_sum_shift]
  generalize hf : (fun n : ℕ => μ fun i => (E i).twist (n • e.unit (h i))) = f
  simp only [congr_fun hf, smul_eq_mul, mul_one] at this ⊢
  calc _ = (-1 : ℤ) ^ (S.width + 1) • ∑ T : Finset (Fin (S.width + 1)), (-1 : ℤ) ^ #T • f (n + #T) := by
        rw [← powerset_univ, sum_powerset_apply_card fun k => (-1 : ℤ) ^ k • f (n + k), card_fin, smul_sum]
        refine sum_congr rfl fun k m => ?_
        rw [← pow_sub_mul_pow (-1 : ℤ) (mem_range_succ_iff.1 m)]
        obtain z | z := neg_one_pow_eq_or ℤ k <;> rw [z] <;> module
    _ = 0 := smul_eq_zero_of_right _ <| .trans (by
        rw [← Fintype.sum_fiberwise (#· |>.bodd), Fintype.sum_bool, sub_eq_neg_add, ← sum_neg_distrib]
        congr! 2 with T - T <;> simp [neg_one_pow_eq_pow_mod_two (n := #T.1), Nat.mod_two_of_bodd, T.2]) this

end Sums

theorem eq_of_bounded {r : ℕ} {f : ℕ → ℝ} (z : (fwdDiff 1)^[r] f = 0) (b : ∃ C, ∀ᶠ n in atTop, |f n| ≤ C) (n) : f n = f 0 := by
  induction r generalizing f n with
  | zero => exact congr($z n).trans congr($z.symm 0)
  | succ r ih =>
    obtain ⟨C, b⟩ := b
    replace ih := ih z ⟨C + C, (((tendsto_add_atTop_nat 1).eventually b).and b).mono fun _ h => (abs_sub ..).trans (add_le_add h.1 h.2)⟩
    have (n : ℕ) : f n = f 0 + n * fwdDiff 1 f 0 := n.rec (by simp) fun n h => by have := ih n; unfold fwdDiff at *; push_cast; linarith
    rw [this, add_eq_left, mul_eq_zero]
    refine .inr (by_contra fun ne => ?_)
    obtain ⟨k, l, g⟩ := (b.and ((tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 ne)).eventually_gt_atTop (C + |f 0|))).exists
    have m := abs_sub (f k) (f 0)
    rw [sub_eq_of_eq_add' (this k), abs_mul, Nat.abs_cast] at m
    linarith

variable {μ : (I → X.Mod) → ℝ} {l : Filter I}

variable (p W μ l) in
structure Gauge : Prop where
  sums : Sums p W μ
  le : ∃ (c : ℕ) (C : ℝ), ∀ E x, Big p W E → (∀ᶠ i in l, ∀ v, (∀ k, v k ≤ c * p i) → finrank A ((E i).deg (e.unit v)) ≤ x * W i) → |μ E| ≤ C * x

theorem Gauge.copies (H : Gauge p W' μ l) (b : Big p W E) {ι : I → Type} [∀ i, Fintype (ι i)] (pos : ∀ i, 0 < Fintype.card (ι i)) (eq : ∀ i, W' i = W i * Fintype.card (ι i))
    {n : I → ℕ} {C t : ℝ} (le : ∀ i, n i ≤ C * Fintype.card (ι i)) (lim : Tendsto (fun i => (n i / Fintype.card (ι i) : ℝ)) l (𝓝 t)) (nn : 0 ≤ t) :
    μ (fun i => .pi fun _ : Fin (n i) => E i) = t * μ fun i => .pi fun _ : ι i => E i := by
  let v (i) := Fintype.card (ι i)
  let M : AddSubmonoid (I → ℕ) := ⟨⟨{n | ∃ C : ℝ, ∀ i, n i ≤ C * v i}, fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C + D, fun i => by simpa [add_mul] using add_le_add (a i) (b i)⟩⟩, 0, by simp⟩
  have big (n : M) : Big p W' fun i => .pi fun _ : Fin (n.1 i) => E i := have ⟨_, h⟩ := n.2; b.copies (by simpa using h) eq
  let f : M →+ ℝ := .mk' (fun n => μ fun i => .pi fun _ : Fin (n.1 i) => E i) fun m n => H.sums (big (m + n)) fun i => seq_pi finSumFinEquiv fun _ => b.nice i
  let x : M := ⟨n, C, le⟩; let y : M := ⟨v, 1, by simp⟩
  rw [H.sums (b.copies (ι := ι) (C := 1) (by simp) eq) fun i => seq_pi (α := Fin (v i)) (β := Fin 0) (Fintype.equivOfCardEq (by simp [v])) fun _ => b.nice i]
  change f x = t * (f y + f 0)
  obtain ⟨D, bound⟩ : ∃ D, ∀ m n : M, (∀ᶠ i in l, |(m.1 i - n.1 i : ℝ)| ≤ 1 * v i) → |f m - f n| ≤ D := by
    obtain ⟨c, C, le⟩ := H.le
    obtain ⟨x, size⟩ := b.le c
    let d (m n : M) : M := ⟨m.1 - n.1, m.2.imp fun _ h i => le_trans (Nat.cast_le.2 (Nat.sub_le ..)) (h i)⟩
    have (m n : M) (h : ∀ᶠ i in l, |(m.1 i - n.1 i : ℝ)| ≤ 1 * v i) : |f (d m n)| ≤ C * x := le _ x (big _) <| h.mono fun i h u k => by
      rw [finrank_deg_pi (fun _ => b.nice i) (e.unit_mem_cone u), sum_const, smul_eq_mul, Nat.cast_mul, eq, card_fin, ← mul_assoc, mul_comm]
      exact mul_le_mul (size i u k) (Nat.cast_le.2 (Nat.sub_le_of_le_add (Nat.cast_le (α := ℝ).1 (by push_cast; linarith [le_of_abs_le h])))) (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans (size i u k))
    refine ⟨_, fun m n h => le_trans ?_ ((abs_sub ..).trans (add_le_add (this m n h) (this n m (by simpa only [abs_sub_comm] using h))))⟩
    rw [sub_eq_sub_iff_add_eq_add.2 (show f m + f (d n m) = f (d m n) + f n by rw [← map_add, ← map_add]; congr 1; ext; simp [d]; omega)]
  have (k : ℕ) : |k * (f x - t * f y)| ≤ D + |f y| := by
    have near := Nat.abs_sub_floor_le (mul_nonneg k.cast_nonneg nn)
    have lt : |k * t - ⌊k * t⌋₊| < 1 := by rw [abs_of_nonneg (sub_nonneg.2 (Nat.floor_le (by positivity)))]; linarith [Nat.lt_floor_add_one (k * t)]
    have := bound (k • x) (⌊k * t⌋₊ • y) <| (((lim.const_mul (k : ℝ)).sub_const _).abs.eventually_le_const lt).mono fun i h => by
      have p : (0 : ℝ) < v i := mod_cast pos i
      rw [← div_le_iff₀ p, ← abs_of_pos p, ← abs_div]
      convert h using 2; simp [x, y, v] at p ⊢; field_simp
    refine le_trans (le_of_eq ?_) ((abs_sub ..).trans (add_le_add this ((abs_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg (f y)) near))))
    simp only [map_nsmul, nsmul_eq_mul]; ring_nf
  simpa [sub_eq_zero] using eq_of_bounded (r := 2) (f := fun k => k * (f x - t * f y)) (by ext; simp [fwdDiff]; ring) ⟨_, .of_forall this⟩ 1

end GaussianVarieties.Fibre
