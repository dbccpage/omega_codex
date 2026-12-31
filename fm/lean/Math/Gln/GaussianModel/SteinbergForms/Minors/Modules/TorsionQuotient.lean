import Gln.GaussianModel.SteinbergRankThree.Picard.SaturatedDiagonals

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lin.Sub Finset SteinbergRankThree SteinbergRankThree.Picard SteinbergRankThree.Picard.Modules

variable [SteinbergRankThree.Datum] {κ S α : Type} [CommRing S] [DecidableEq κ] {sec : (κ → ℕ) → AddSubgroup S} {D n a : κ → ℕ} {K Ω : Lin} [Tensor K] [ValuedField K]
  [Tensor Ω] (e : SitedFieldEmbedding K Ω) {O : (κ → ℕ) → (κ → ℕ) → S → Bop K} {N : (κ → ℕ) → K.Sub Unit} {Z : α → (κ → ℕ) → K.Sub Unit} {x : ∀ j, Fin (n j) → S}
  {ϖ : S} {U V : Set Site} (C : Integral sec D O N Z x ϖ U V)

def ring : Bop K →+* Ω.Map Unit Unit := (e.onEnd Unit).comp ⟨⟨⟨Bop.val, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem ring_apply (r) : ring e r = e.onMap (Bop.val r) := rfl
theorem image_ring (r Y) : (ring e r).image (e Y) = e ((Bop.val r).image Y) := (e.map_image ..).symm
theorem on_ring {r : Bop K} (h : r.On U) : On U (ring e r).graph := by rw [ring_apply, ← e.map_graph]; exact e.on h

variable (V) in
abbrev act : integers K V →+* Ω.Map Unit Unit := (ring e).comp (integers K V).subtype

theorem range_act (r) : (act e V r).image ⊤ = e (r.1.val.image ⊤) := by rw [← image_ring]; simp

abbrev top : (κ → ℕ) → Ω.Sub Unit := (C.graded (act e V)).top

variable (U Z) in
def words : Set ((κ → ℕ) → Ω.Sub Unit) := latticeClosure ((fun X _ => X) '' {X | On Uᶜ X} ∪ .range fun i a => e (Z i a))

theorem exists_coherent {Y} (m : Y ∈ words e Z U) :
    ∃ Y', Coherent sec D (.id Ω) (act e V) {b | b.1.On U} (On Uᶜ) C.op Y' ∧ ∀ a ≤ D, Y' a = (ring e (C.b a)).preimage (Y a) := by
  obtain ⟨W, w, h⟩ : ∃ W, Coherent sec D (.id Ω) (act e V) {b | b.1.On U} (On Uᶜ) C.up W ∧
      ∀ a ≤ D, (ring e (C.g a)).image (W a) ≤ Y a ∧ (ring e (C.c a)).image (Y a) ≤ W a := by
    induction m using latticeClosure_sup_inf_induction with
    | mem _ m =>
      obtain ⟨X, o, rfl⟩ | ⟨r, rfl⟩ := m
      · have k {r : Bop K} (h : r.On U) := image_le_of_off (on_ring e h) o disjoint_compl_right
        exact ⟨_, .const o fun a => (C.on a).2.2, fun a _ => ⟨k (C.on a).1, k (C.on a).2.1⟩⟩
      refine ⟨_, .rational (C.p r) fun e l m => (C.comm e l m).2.2.2 r, fun a l => ?_⟩
      simp only [range_act, image_ring]
      exact ⟨e.mono (C.sub r l).1, e.mono (C.sub r l).2⟩
    | sup _ _ _ _ h k =>
      obtain ⟨_, x, h⟩ := h; obtain ⟨_, y, k⟩ := k
      exact ⟨_, x.sup y, fun a l => by simp only [Pi.sup_apply, Lin.Map.image_sup]; exact ⟨sup_le_sup (h a l).1 (k a l).1, sup_le_sup (h a l).2 (k a l).2⟩⟩
    | inf _ _ _ _ h k =>
      obtain ⟨_, x, h⟩ := h; obtain ⟨_, y, k⟩ := k
      exact ⟨_, x.inf y, fun a l => ⟨image_inf_le (h a l).1 (k a l).1, image_inf_le (h a l).2 (k a l).2⟩⟩
  refine ⟨_, w.preimage C.f fun e l m => (C.comm e l m).2.2.1, fun a l => ?_⟩
  have p := congrArg (ring e) (C.factor l).1; have q := congrArg (ring e) (C.factor l).2
  rw [map_mul] at p q
  ext y; simp only [Lin.Map.mem_preimage]
  exact ⟨fun m => (h a l).1 (Lin.Map.mem_image.2 ⟨_, m, congr($q y)⟩), fun m => (h a l).2 (Lin.Map.mem_image.2 ⟨_, m, congr($p y)⟩)⟩

theorem basis (l : a ≤ D) : (ring e (C.b a)).image (top e C a) = e (N a) ∧ top e C a ⊓ (ring e (C.b a)).preimage ⊥ = ⊥ := by
  simp only [top, range_act, image_ring]
  refine ⟨congrArg _ (C.basis l).1, ?_⟩
  have := congrArg (e.toHom ·) (C.basis l).2
  rwa [e.toHom.map_inf, e.toHom.map_preimage, e.toHom.map_bot] at this

theorem rk_preimage (l : a ≤ D) {W} (s : W ≤ e (N a)) : rk (top e C a ⊓ (ring e (C.b a)).preimage W) = rk W := by
  rw [← (ring e (C.b a)).rk_exact, Lin.Map.ker, inf_right_comm, (basis e C l).2, Lin.Map.image_inf_preimage, (basis e C l).1]; simp [s]

theorem defect_eq {d : ℕ → κ → ℕ} {q h} {s : Fin h → S} (mem : ∀ c, s c ∈ sec q) (step : ∀ m, d m + q = d (m + 1)) (low : ∀ {m}, m ≤ h → d m ≤ D)
    {X : Ω.Sub Unit} (off : On Uᶜ X) (A B W : ℕ → _) (k : ∀ m ≤ h, letI f (W) := top e C (d m) ⊓ (ring e (C.b (d m))).preimage W
      A m = f (e (N (d m)) ⊓ X) ∧ B m = f (e (N (d m)) ⊓ X ⊓ W m)) :
    defect (fun m c => act e V (C.op (d m) (d (m + 1)) (s c))) A B =
      defect (fun m c => ring e (O (d m) (d (m + 1)) (s c))) (fun m => e (N (d m)) ⊓ X) W := by
  have basis {m} (l : m ≤ h) := basis e C (low l)
  refine defect_preimage (fun m => ring e (C.b (d m))) _ (fun m l => ⟨(basis l).2, inf_le_left.trans (basis l).1.ge, k m l⟩) fun m l c => ?_
  have comm := C.comm (step m) (low l) (mem c)
  have p := congrArg (ring e) comm.2.1
  rw [map_mul, map_mul] at p
  have into {y} := (C.graded (act e V)).act_top (x := y) (step m) (low l) (mem c)
  refine ⟨image_inf_le ?_ (image_le_of_off (on_ring e comm.1) off disjoint_compl_right), fun y k => ⟨into k, congr($p y)⟩⟩
  rw [← (basis l).1, ← (basis l.le).1, Lin.Map.image_le_iff, Lin.Map.image_le_iff]
  exact fun y k => Lin.Map.mem_preimage.2 (Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, into k, congr($p y)⟩))

theorem exists_kills (pow : ∀ m, ϖ ^ m ∈ sec 0) (T : Torsion (uniformiser K V)) : ∃ M, (C.graded T.act).Kills 0 (ϖ ^ M) :=
  T.nilpotent.imp fun M z a l y _ => by
    rw [add_zero] at l ⊢
    have k (m) : C.op a a (ϖ ^ m) = C.op a a 1 * C.op a a ϖ ^ m := by
      induction m with
      | zero => simp
      | succ m k => rw [pow_succ, C.op_mul (add_zero a) (add_zero a) l (pow m) (pow_one ϖ ▸ pow 1), k, pow_succ, mul_assoc]
    obtain ⟨r, d⟩ := C.small l
    have c : Commute (uniformiser K V) r := Subtype.ext ((Bop.on_power (K := K) ∅ 1).central r.1)
    change T.act _ y ∈ ⊥
    rw [k, d, c.mul_pow, map_mul, map_mul, map_pow, z]; simp

include C in
theorem exists_torsion [Fintype κ] (adic : Picard.Adic e) (count : V.Countable) (sub : U ⊆ V) (pow : ∀ m, ϖ ^ m ∈ sec 0)
    (net : ∀ j c, x j c ∈ sec (Pi.single j 1)) {X : Ω.Sub Unit} {Y} (off : On Uᶜ X) (ties : Y ∈ words e Z U) {η : ℝ} (pos : 0 < η) :
    letI M (a) := e (N a) ⊓ X
    ∃ (E : Graded sec D) (A B : E.Sub) (l : B.obj ≤ A.obj), E.Regular x ∧ (∃ M, E.Kills 0 (ϖ ^ M)) ∧
      (∀ a ≤ D, |rk (A.obj a) - rk (B.obj a) - exc (M a) (Y a)| ≤ η) ∧ ∀ j a, letI d (m : ℕ) := a + m • Pi.single j 1; d (n j) ≤ D →
        letI t (m c) := ring e (O (d m) (d (m + 1)) (x j c))
        A.graded.defect a (Pi.single j 1) (x j) ≤ defect t (M <| d ·) ⊥ + η ∧
          (A.quot B l).defect a (Pi.single j 1) (x j) ≤ defect t (M <| d ·) (Y <| d ·) + η := by
  obtain ⟨X', cx, ex⟩ := exists_coherent e C (subset_latticeClosure (.inl ⟨X, off, rfl⟩))
  obtain ⟨Y', cy, ey⟩ := exists_coherent e C ties
  obtain ⟨T, A, B, le, h⟩ := C.toPresented.exists_torsion (e := .id Ω) (φ := act e V) (fun _ => e.map_graph ..) (adic count sub) cx cy x pos
  have source {a} (l : a ≤ D) : (top e C ⊓ X') a = top e C a ⊓ (ring e (C.b a)).preimage (e (N a) ⊓ X) := by
    rw [Pi.inf_apply, ex a l, Lin.Map.preimage_inf, ← inf_assoc, inf_eq_left.2 (Lin.Map.image_le_iff.1 (basis e C l).1.le)]
  have rel {a} (l : a ≤ D) : (top e C ⊓ X' ⊓ Y') a = top e C a ⊓ (ring e (C.b a)).preimage (e (N a) ⊓ X ⊓ Y a) := by
    rw [Pi.inf_apply, source l, ey a l, inf_assoc, ← Lin.Map.preimage_inf]
  refine ⟨_, A, B, le, fun j => (C.splits j).exact _, exists_kills C pow T, fun a l => ?_, fun j a l => ?_⟩
  · rw [excess_eq_rank_sub_rank_inf₂, ← rk_preimage e C l (inf_le_left (b := X)), ← rk_preimage e C l (inf_le_of_left_le (b := Y a) inf_le_left), ← rel l, ← source l]
    exact (h a l).1
  have low {m} (k : m ≤ n j) : a + m • Pi.single j 1 ≤ D := le_trans (by dsimp only; gcongr) l
  have bound {X} := defect_eq e C (d := fun m => a + m • Pi.single j 1) (X := X) (net j) (fun _ => by rw [succ_nsmul, add_assoc]) low
  replace h := (h a (le_self_add.trans l)).2 j
  rw [(C.graded (act e V)).koszul_eq_koszulMap] at h
  let d (X : (κ → ℕ) → Ω.Sub Unit) (m : ℕ) := X (a + m • Pi.single j 1)
  have p := bound off (d (top e C ⊓ X')) ⊥ ⊥ fun m l => ⟨source (low l), by simp only [Pi.bot_apply, inf_bot_eq, (basis e C (low l)).2]⟩
  have q := bound off (d (top e C ⊓ X')) (d (top e C ⊓ X' ⊓ Y')) (d Y) fun m l => ⟨source (low l), rel (low l)⟩
  exact ⟨h.1.trans (add_le_add_left p.le _), h.2.trans (add_le_add_left q.le _)⟩

end SteinbergForms.Minors.Modules
