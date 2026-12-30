import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.ExactFormula

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal
variable {R 𝔾 ι : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {I J B : Set (ℝ × R)} {a w w' t T D C : ℝ} {f s s' b m : R}

def rationalSubring : Subring ℝ := (Rat.castHom ℝ).range

@[simp] theorem cast_mem (t : ℚ) : (t : ℝ) ∈ rationalSubring := ⟨t, rfl⟩

theorem rats_countable : (rationalSubring : Set ℝ).Countable := Set.countable_range _

variable (𝔾) in
structure Nice (Y : Geometry R) (C : ℝ) : Prop where
  sym : Y.Symmetric 𝔾
  strong : Y.Strong 𝔾
  hom : Y.Uniform 𝔾 C
  ample : Y.Ample
  loose : Y.Loose
  pos : 0 < C
  empty {t : ℝ} : t ≤ 0 → Y.Γ t = ⊥

structure IsGens (I : Set (ℝ × R)) : Prop where
  count : I.Countable
  mem : ∀ p ∈ I, p.2 ∈ sec R p.1
  rat : ∀ p ∈ I, p.1 ∈ rationalSubring

def mv (g : 𝔾) (I : Set (ℝ × R)) : Set (ℝ × R) := (fun p => (p.1, g • p.2)) '' I

namespace IsGens

theorem empty : IsGens (∅ : Set (ℝ × R)) := by constructor <;> simp

theorem union (h : IsGens I) (k : IsGens J) : IsGens (I ∪ J) := ⟨h.1.union k.1, fun p => Or.rec (h.2 p) (k.2 p), fun p => Or.rec (h.3 p) (k.3 p)⟩

theorem single (m : f ∈ sec R w) (r : w ∈ rationalSubring) : IsGens {(w, f)} := by constructor <;> simp [m, r]

theorem insert (h : IsGens I) (m : f ∈ sec R w) (r : w ∈ rationalSubring) : IsGens (insert (w, f) I) := (single m r).union h

theorem mono (h : IsGens J) (l : I ⊆ J) : IsGens I := ⟨h.1.mono l, fun p m => h.2 p (l m), fun p m => h.3 p (l m)⟩

theorem range [Countable ι] {w : ι → ℝ} {f : ι → R} (m : ∀ i, f i ∈ sec R (w i)) (r : ∀ i, w i ∈ rationalSubring) : IsGens (.range fun i => (w i, f i)) :=
  ⟨Set.countable_range _, Set.forall_mem_range.2 m, Set.forall_mem_range.2 r⟩

theorem mv {Y : Space R} (h : IsGens I) (sym : Y.Symmetric 𝔾) (g : 𝔾) : IsGens (mv g I) :=
  ⟨h.1.image _, Set.forall_mem_image.2 fun p m => sym.sec g (h.2 p m), Set.forall_mem_image.2 h.3⟩

end IsGens

theorem sec_mul (h : s ∈ sec R a) (k : s' ∈ sec R w) (e : a + w = w' := by linarith) : s * s' ∈ sec R w' := e ▸ mul_mem_sec h k

section
variable (Y : Space R)

def cl (I : Set (ℝ × R)) (D : ℝ) : Submodule Y.Λ Y.Amb := Y.G.closure (Y.ideal I D)

def secs (I : Set (ℝ × R)) (w : ℝ) : AddSubgroup R where
  carrier := {f | f ∈ sec R w ∧ ∀ ⦃t⦄, ∀ ξ ∈ Y.Γ t, f • ξ ∈ cl Y I (w + t)}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := ⟨add_mem h.1 k.1, fun _ ξ m => by rw [add_smul]; exact add_mem (h.2 ξ m) (k.2 ξ m)⟩

structure Takes (a : ℝ) (s : R) (I B : Set (ℝ × R)) : Prop where
  mem : s ∈ sec R a
  smul {D ξ} : ξ ∈ cl Y I D → s • ξ ∈ cl Y B (a + D)

variable {Y} {ξ : Y.Amb} {X : Submodule Y.Λ Y.Amb}

theorem sec_smul (h : s ∈ sec R a) (k : ξ ∈ Y.Γ t) (e : a + t = D := by linarith) : s • ξ ∈ Y.Γ D := e ▸ Y.smul_mem h k

theorem idealSections_smul (h : s ∈ secs Y I a) (k : ξ ∈ Y.Γ t) (e : a + t = D := by linarith) : s • ξ ∈ cl Y I D := e ▸ h.2 ξ k

@[simp] theorem G_cl : Y.G X (cl Y I D) = Y.G X (Y.ideal I D) := Y.G.closure_right ..

theorem le_cl : X ≤ cl Y I D ↔ Y.G X (Y.ideal I D) = 0 := Y.G.le_closure_iff

theorem ideal_eq : Y.ideal I D = ⨆ p ∈ I, Y.im p.2 (D - p.1) := iSup_subtype

theorem ideal_union : Y.ideal (I ∪ J) D = Y.ideal I D ⊔ Y.ideal J D := by simp only [ideal_eq, iSup_union]

theorem ideal_insert : Y.ideal (insert (w, f) I) (w + t) = Y.im f t ⊔ Y.ideal I (w + t) := by simp only [ideal_eq, iSup_insert, add_sub_cancel_left]

@[simp] theorem ideal_empty : Y.ideal ∅ D = ⊥ := by simp [ideal_eq]

@[gcongr] theorem ideal_mono (h : I ⊆ J) : Y.ideal I D ≤ Y.ideal J D := by rw [ideal_eq, ideal_eq]; exact biSup_mono h

theorem cl_mono (h : I ⊆ J) : cl Y I D ≤ cl Y J D := Y.G.closure_mono (ideal_mono h)

theorem ideal_sections_mono (h : I ⊆ J) : secs Y I w ≤ secs Y J w := fun _ m => ⟨m.1, fun _ ξ x => cl_mono h (m.2 ξ x)⟩

theorem mem_ideal_sections (h : (w, f) ∈ I) (m : f ∈ sec R w) : f ∈ secs Y I w :=
  ⟨m, fun t ξ x => Y.G.le_closure _ (mem_iSup_of_mem (⟨_, h⟩ : I) ⟨ξ, by simpa, rfl⟩)⟩

theorem IsGens.secs (h : IsGens I) {p} (m : p ∈ I) : p.2 ∈ secs Y I p.1 := mem_ideal_sections m (h.mem p m)

theorem IsGens.ne_top (h : IsGens I) : Y.G (Y.ideal I D) X ≠ ∞ := Y.ne_top (Y.ideal_le h.mem D)

theorem ideal_sections_mul (h : f ∈ secs Y I w) (k : b ∈ sec R a) (e : w + a = w' := by linarith) : f * b ∈ secs Y I w' :=
  ⟨sec_mul h.1 k, fun _ ξ x => mul_smul f b ξ ▸ idealSections_smul h (Y.smul_mem k x)⟩

namespace Takes

theorem of_gens (m : s ∈ sec R a) (h : ∀ p ∈ I, s * p.2 ∈ secs Y B (a + p.1)) : Takes Y a s I B := ⟨m, fun {D _} x =>
  ((Y.G.closed_closure _).comap (Y.act s)) ((Y.G.closure_left ..).trans <| Y.G.eq_zero <| iSup_le fun p : I => Y.times_le.2 fun ξ x =>
    show s • p.1.2 • ξ ∈ cl Y B (a + D) from mul_smul s _ ξ ▸ idealSections_smul (h p p.2) x) x⟩

theorem of_commute (h : IsGens I) (m : s ∈ sec R a) (c : ∀ p ∈ I, Commute s p.2) : Takes Y a s I I :=
  of_gens m fun p k => (c p k).eq ▸ ideal_sections_mul (h.secs k) m

theorem secs (h : Takes Y a s I B) (k : f ∈ secs Y I w) (e : a + w = w' := by linarith) : s * f ∈ secs Y B w' :=
  ⟨sec_mul h.1 k.1, fun _ ξ x => by rw [mul_smul, ← e, add_assoc]; exact h.smul (k.2 ξ x)⟩

end Takes

theorem cl_le (h : ∀ p ∈ I, p.2 ∈ secs Y B p.1) : cl Y I D ≤ cl Y B D := fun _ x => by
  simpa using (Takes.of_gens (Y := Y) (I := I) (B := B) (const_mem (one_mem _)) (by simpa only [one_mul, zero_add])).smul x

theorem ideal_sections_le (h : ∀ p ∈ I, p.2 ∈ secs Y B p.1) : secs Y I w ≤ secs Y B w := fun _ m => ⟨m.1, fun _ ξ x => cl_le h (m.2 ξ x)⟩

end

namespace Nice
variable {Y : Geometry R} (h : Nice 𝔾 Y C)
include h

theorem len_pos (p : 0 < t) : 0 < Y.len (Y.Γ t) := by
  obtain ⟨v, pv, d, vol⟩ := h.ample.volume
  rw [vol t p]; positivity

theorem raise (i : IsGens I) (p : 0 < T) (l : T ≤ t) (k : Y.im m T ≤ cl Y.toSpace I (w + T)) : Y.im m t ≤ cl Y.toSpace I (w + t) := by
  obtain rfl | l := l.eq_or_lt
  · exact k
  have := Y.raise (u := 0) (h.hom.generate h.sym h.ample (sub_pos.2 l) p) i.count (Y.G.zero_trans (le_cl.1 k) (Y.G.eq_zero le_sup_right))
  exact le_cl.2 (by simpa [add_comm t] using this)

theorem mem_idealSections_of_im_le_cl (i : IsGens I) (mem : f ∈ sec R w) (k : ∀ n : ℕ, Y.im f (1 / (n + 1)) ≤ cl Y.toSpace I (w + 1 / (n + 1))) : f ∈ secs Y.toSpace I w := by
  refine ⟨mem, fun t ξ x => ?_⟩
  obtain p | p := le_or_gt t 0
  · rw [h.empty p, Submodule.mem_bot] at x; simp [x]
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  exact h.raise i Nat.one_div_pos_of_nat l.le (k n) ⟨ξ, x, rfl⟩

theorem solve (i : IsGens I) (sf : f ∈ sec R w) (k : m ∈ secs Y.toSpace (insert (w, f) I) w') (e : w + a = w' := by linarith) : ∃ b ∈ sec R a, m - f * b ∈ secs Y.toSpace I w' := by
  obtain ⟨b, mem, null⟩ := Geometry.solve_mod h.loose h.strong h.ample i.mem (u := f) (T := a) k.1 fun δ _ => by
    rw [← e, add_assoc, ← ideal_insert]; exact le_cl.1 (Y.times_le.2 fun _ x => idealSections_smul k x)
  exact ⟨b, mem, h.mem_idealSections_of_im_le_cl i (sub_mem k.1 (sec_mul sf mem)) fun n => le_cl.2 (null n)⟩

theorem near (k : m ∈ secs Y.toSpace I w) {δ : ℝ} (p : 0 < δ) (Z : AddSubmonoid R) (sub : ∀ q ∈ I, ∀ b ∈ sec R (w + δ - q.1), q.2 * b ∈ Z) :
    ∃ τ ∈ sec R δ, 1 - δ ≤ ‖τ‖ ∧ m * τ ∈ Z := by
  have pos := h.len_pos p
  obtain ⟨S, near⟩ := exists_finset_near Y.G (c := .ofReal (δ * Y.len (Y.Γ δ))) (Y.ne_top (Y.im_le k.1 δ)) ((le_cl.1 (Y.times_le.2 (k.2 (t := δ)))).trans_lt (by positivity))
  obtain ⟨τ, mem, rank, b, sb, eq⟩ := exists_factor h.strong pos p.le near.le
  exact ⟨τ, mem, rank, eq ▸ sum_mem fun q _ => sub _ q.1.2 _ (sb q)⟩

theorem len_smul (g : 𝔾) {s : ι → R} {w : ι → ℝ} (m : ∀ i, s i ∈ sec R (w i)) (D) : Y.G (⨆ i, Y.im (g • s i) (D - w i)) ⊥ = Y.G (⨆ i, Y.im (s i) (D - w i)) ⊥ := by
  have this (X : ι → Submodule Y.Λ Y.Amb) : Y.G (⨆ i, X i) ⊥ = ⨆ S : Finset ι, Y.G (⨆ i : S, X i) ⊥ := by
    classical rw [iSup_eq_iSup_finset X, Y.G.iSup_left (X := fun S : Finset ι => ⨆ i ∈ S, X i) (Monotone.directed_le fun _ _ l => biSup_mono fun _ => Finset.mem_of_subset l)]; simp only [iSup_subtype]
  have fin {s : ι → R} (m : ∀ i, s i ∈ sec R (w i)) (S : Finset ι) : Y.G (⨆ i : S, Y.im (s i) (D - w i)) ⊥ ≠ ∞ :=
    Y.ne_top (t := D) (iSup_le fun i => Y.times_le.2 fun _ x => sec_smul (m i) x)
  rw [this, this]
  exact iSup_congr fun S => (ENNReal.toReal_eq_toReal_iff' (fin (h.sym.sec g <| m ·) S) (fin m S)).1 (h.strong.len g D fun i : S => m i)

theorem excess_smul_ideal (g : 𝔾) (i : IsGens I) {s : ι → R} (m : ∀ i, s i ∈ sec R w) (t) :
    Y.G (⨆ i, Y.im (g • s i) t) (Y.ideal (mv g I) (w + t)) = Y.G (⨆ i, Y.im (s i) t) (Y.ideal I (w + t)) := by
  have e : Y.ideal (mv g I) (w + t) = ⨆ p : I, Y.im (g • p.1.2) (w + t - p.1.1) := by rw [ideal_eq, mv, iSup_image, iSup_subtype]
  have := h.len_smul g (s := Sum.elim (fun p : I => p.1.2) s) (w := Sum.elim (·.1.1) fun _ => w) (Sum.rec (fun p => i.mem p p.2) m) (w + t)
  simp only [iSup_sum, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, Y.G.sup_left, sup_bot_eq, h.len_smul g fun p : I => i.mem p p.2] at this
  exact e ▸ (ENNReal.add_right_inj i.ne_top).1 this

theorem im_smul (g : 𝔾) (i : IsGens I) (m : s ∈ sec R w) (t) : Y.G (Y.im (g • s) t) (Y.ideal (mv g I) (w + t)) = Y.G (Y.im s t) (Y.ideal I (w + t)) := by
  simpa only [ciSup_const] using h.excess_smul_ideal g i (fun _ : Unit => m) t

theorem coker_smul (g : 𝔾) (i : IsGens I) (t) : Y.G (Y.Γ t) (Y.ideal (mv g I) t) = Y.G (Y.Γ t) (Y.ideal I t) := by
  simpa using h.im_smul g i (const_mem (one_mem _)) t

theorem smul_mem_idealSections (g : 𝔾) (i : IsGens I) (m : f ∈ secs Y.toSpace I w) : g • f ∈ secs Y.toSpace (mv g I) w :=
  ⟨h.sym.sec g m.1, fun t => Y.times_le.1 (le_cl.2 ((h.im_smul g i m.1 t).trans (le_cl.1 (Y.times_le.2 (m.2 (t := t))))))⟩

end Nice
end FormsAsCovers.Blur.ModuleRanks.Formula
