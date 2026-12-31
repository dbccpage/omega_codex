import Gln.GaussianModel.SteinbergRankThree.Picard.PresentedModules
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.HomologyRank
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots

noncomputable section

namespace SteinbergRankThree.Picard
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lin.Sub Filter Topology Finset Modules

variable {κ S α : Type} [CommRing S] {sec : (κ → ℕ) → AddSubgroup S} {D : κ → ℕ} {Ω : Lin} [Tensor Ω]

theorem Graded.koszul_eq_koszulMap (E : Graded sec D) (a d) {n} (s : Fin n → S) :
    E.koszul a d s = koszulMap fun m c => E.act (a + m • d) (a + (m + 1) • d) (s c) := by
  unfold koszul koszulMap
  refine congrArg Lin.Map.matrix (funext₂ fun I J => sum_congr rfl fun c m => ?_)
  split_ifs with e
  exacts [by simp only [← e, card_erase_add_one m], rfl]

theorem defect_preimage {h : ℕ} {t t' : ℕ → Fin h → Ω.Map Unit Unit} (f : ℕ → Ω.Map Unit Unit) (T : ℕ → _) {A B N Z : ℕ → _}
    (iso : ∀ m ≤ h, T m ⊓ (f m).preimage ⊥ = ⊥ ∧ N m ≤ (f m).image (T m) ∧ A m = T m ⊓ (f m).preimage (N m) ∧ B m = T m ⊓ (f m).preimage (N m ⊓ Z m))
    (comm : ∀ m < h, ∀ c, (t' m c).image (N m) ≤ N (m + 1) ∧ ∀ x ∈ T m, t m c x ∈ T (m + 1) ∧ f (m + 1) (t m c x) = t' m c (f m x)) :
    defect t A B = defect t' N Z := by
  have le (I : Finset (Fin h)) : #I ≤ h := by simpa using card_le_univ I
  have step (I : Finset (Fin h)) (c) (m : c ∈ I) : letI m := #(I.erase c)
      (t' m c).image (N m) ≤ N #I ∧ ∀ x ∈ T m, t m c x ∈ T #I ∧ f #I (t m c x) = t' m c (f m x) := by
    simpa only [card_erase_add_one m] using comm _ ((card_erase_lt_of_mem m).trans_le (le I)) c
  convert homology_preimage (K := koszulMap t) (K' := koszulMap t') (f := .pi fun I => f #I) (T := chains h T) (N := chains h N) (chains h Z)
    (fun x m z => ?_) (fun x m => ?_) ?_ (Lin.Map.image_le_iff.2 fun x m => ?_) using 1
  · refine congrArg₂ (homology _) ?_ ?_ <;> ext <;> simp [chains, (iso _ (le _)).2.2, forall_and]
  · rfl
  · exact funext fun p => congrFun (Lin.Sub.mem_bot.1 ((iso _ (le p.1)).1.le
      ⟨Lin.Sub.mem_pi.1 m p.1, by simpa [funext_iff] using fun i => congrFun z (p.1, i)⟩)) p.2
  · replace m := Lin.Sub.mem_pi.1 m
    refine ⟨Lin.Sub.mem_pi.2 fun I => koszulMap_apply t x I ▸ sum_mem fun c k => zsmul_mem ((step I c k).2 _ (m _)).1 _, funext fun ⟨I, i⟩ => ?_⟩
    rw [congrFun (koszulMap_apply t' _ I) i]
    simp only [Lin.Map.pi_apply, koszulMap_apply, koszul, map_sum, map_zsmul]
    exact congrFun (sum_congr rfl fun c k => congrArg _ ((step I c k).2 _ (m _)).2) i
  · rw [chains, chains, Lin.Map.image_pi]; exact fun x m => Lin.Sub.mem_pi.2 fun I => (iso _ (le I)).2.1 (Lin.Sub.mem_pi.1 m I)
  · exact Lin.Map.mem_preimage.2 <| Lin.Sub.mem_pi.2 fun I => koszulMap_apply t' x I ▸ sum_mem fun c k =>
      zsmul_mem ((step I c k).1 (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pi.1 m _, rfl⟩)) _

namespace Presented
variable {R R' I : Type} [Ring R] [Ring R'] {T : I → Type} [∀ i, Ring (T i)] {d : κ → ℕ} {n : ℕ} {s : Fin n → S}

abbrev map (P : Presented R sec D) (f : R →+* R') : Presented R' sec D :=
  ⟨fun a b s => f (P.op a b s), P.one_mem, fun e l s t => by rw [P.op_add e l s t, map_add], fun e k l s t => by rw [P.op_mul e k l s t, map_mul]⟩

abbrev pi (P : ∀ i, Presented (T i) sec D) (one : 1 ∈ sec 0) : Presented (∀ i, T i) sec D :=
  ⟨fun a b s i => (P i).op a b s, one, fun e l s t => funext fun i => (P i).op_add e l s t, fun e k l s t => funext fun i => (P i).op_mul e k l s t⟩

theorem koszul_map (P : Presented R sec D) (f : R →+* R') (a) :
    (P.map f).koszul a d s = f.mapMatrix (P.koszul a d s) ∧ (P.map f).terms a d n = f.mapMatrix (P.terms a d n) :=
  ⟨by ext; simp [koszul, apply_ite f], by simp [terms]⟩

theorem Splits.map {P : Presented R sec D} (h : P.Splits d s) (f : R →+* R') : (P.map f).Splits d s := fun a l =>
  have ⟨h, k, e⟩ := h a l; have m := P.koszul_map (d := d) (s := s) f a
  ⟨f.mapMatrix h, f.mapMatrix k, by simp only [m, ← map_mul, ← map_add, e]⟩

theorem Splits.pi {P : ∀ i, Presented (T i) sec D} (h : ∀ i, (P i).Splits d s) (one) : (pi P one).Splits d s := fun a l => by
  choose h k e using (h · a l)
  refine ⟨.of fun I J => (h · I J), .of fun I J => (k · I J), ?_⟩
  have inj {M N : Matrix (Finset (Fin n)) _ (∀ i, T i)} (e : ∀ i, (Pi.evalRingHom T i).mapMatrix M = (Pi.evalRingHom T i).mapMatrix N) : M = N :=
    funext₃ fun I J i => congr($(e i) I J)
  refine inj fun i => ?_
  have m := (Presented.pi P one).koszul_map (d := d) (s := s) (Pi.evalRingHom T i) a
  simp only [map_add, map_mul, ← m.1, ← m.2]; exact e i

end Presented

variable [Datum] {σ : Scale} {K k : Lin} [Tensor K] [ValuedField K] [Tensor k] [DecidableEq κ] {n : κ → ℕ}

variable (sec D) in
structure Integral (O : (κ → ℕ) → (κ → ℕ) → S → Bop K) (N : (κ → ℕ) → K.Sub Unit) (Z : α → (κ → ℕ) → K.Sub Unit) (x : ∀ j, Fin (n j) → S) (ϖ : S)
    (U V : Set Site) extends Presented (integers K V) sec D where
  (b g c : (κ → ℕ) → Bop K)
  up : (κ → ℕ) → (κ → ℕ) → S → integers K V
  f : (κ → ℕ) → integers K V
  p : α → (κ → ℕ) → integers K V
  «on» (a) : (g a).On U ∧ (c a).On U ∧ ∀ e s, (up a e s).1.On U
  factor {a} : a ≤ D → c a * b a = f a ∧ g a * f a = b a
  basis {a} : a ≤ D → letI T := (op a a 1).1.val.image ⊤; (b a).val.image T = N a ∧ T ⊓ (b a).val.preimage ⊥ = ⊥
  sub {a} (i) : a ≤ D → letI T := (p i a).1.val.image ⊤; (g a).val.image T ≤ Z i a ∧ (c a).val.image (Z i a) ≤ T
  comm {a d e s} : a + d = e → e ≤ D → s ∈ sec d →
    (O a e s).On U ∧ b e * op a e s = O a e s * b a ∧ f e * op a e s = up a e s * f a ∧ ∀ i, p i e ∣ up a e s * p i a
  small {a} : a ≤ D → uniformiser K V ∣ op a a ϖ
  splits (j) : toPresented.Splits (Pi.single j 1) (x j)

variable [Fintype κ] [AdicField σ K] {𝒰 : Ultrafilter ℕ} [Complete Ω] {P : Type} [MulAction 𝔾 P] {𝒮 : Surface Ω 𝔾 P} {v : 𝒮.Var} (τ : RescaledFrameLimit K 𝒰 v)

def RescaledFrameLimit.ring : (ℕ → Bop K) →+* Ω.Map Unit Unit where
  toFun b := τ.map fun n => (b n).val
  map_one' := by simpa using τ.map_ofMat (1 : Mat Unit Unit)
  map_zero' := by simp
  map_add' := by simp
  map_mul' := by simp [Lin.Map.mul_eq_comp]

namespace Integral
variable {O : ℕ → (κ → ℕ) → (κ → ℕ) → S → Bop K} {N : ℕ → (κ → ℕ) → K.Sub Unit} {Z : ℕ → α → (κ → ℕ) → K.Sub Unit} {x : ∀ j, Fin (n j) → S} {ϖ : S}
  {U V : Set Site} (C : ∀ i, Integral sec D (O i) (N i) (Z i) x ϖ U V) {a : κ → ℕ}

variable (V) in
abbrev act : (ℕ → integers K V) →+* Ω.Map Unit Unit := τ.ring.comp ((integers K V).subtype.compLeft ℕ)

abbrev all : Presented (ℕ → integers K V) sec D := .pi (fun i => (C i).toPresented) (C 0).one_mem

abbrev top : (κ → ℕ) → Ω.Sub Unit := ((all C).graded (act τ V)).top

abbrev lim (a : κ → ℕ) : Ω.Map Unit Unit := τ.ring fun i => (C i).b a

variable (U Z) in
def words (e : SitedFieldEmbedding k Ω) : Set ((κ → ℕ) → Ω.Sub Unit) := latticeClosure ((fun X _ => e X) '' {X | On Uᶜ X} ∪ .range fun i a => τ.sub (Z · i a))

omit [Fintype κ]

theorem image_sub (r Y) : (τ.ring r).image (τ.sub Y) = τ.sub fun i => (r i).val.image (Y i) := (τ.sub_image ..).symm

theorem range_act (r) : (act τ V r).image ⊤ = τ.sub fun i => (r i).1.val.image ⊤ := τ.sub_top (ι := Unit) ▸ image_sub ..

theorem exists_coherent {e : SitedFieldEmbedding k Ω} {Y} (m : Y ∈ words τ Z U e) :
    ∃ Y', Coherent sec D e.toEmb (act τ V) {b | ∀ i, (b i).1.On U} (On Uᶜ) (all C).op Y' ∧ ∀ a ≤ D, Y' a = (lim τ C a).preimage (Y a) := by
  obtain ⟨W, w, h⟩ : ∃ W, Coherent sec D e.toEmb (act τ V) {b | ∀ i, (b i).1.On U} (On Uᶜ) (fun a c s i => (C i).up a c s) W ∧
      ∀ a ≤ D, (τ.ring fun i => (C i).g a).image (W a) ≤ Y a ∧ (τ.ring fun i => (C i).c a).image (Y a) ≤ W a := by
    induction m using latticeClosure_sup_inf_induction with
    | mem _ m =>
      obtain ⟨X, o, rfl⟩ | ⟨r, rfl⟩ := m
      · have k {r : ℕ → Bop K} (h : ∀ i, (r i).On U) := image_le_of_off (τ.on_map h) (e.on o) disjoint_compl_right
        exact ⟨_, .const o fun a c s i => ((C i).on a).2.2 c s, fun a _ => ⟨k fun i => ((C i).on a).1, k fun i => ((C i).on a).2.1⟩⟩
      refine ⟨_, .rational (fun a i => (C i).p r a) fun e l m => pi_dvd_iff.2 fun i => ((C i).comm e l m).2.2.2 r, fun a l => ?_⟩
      simp only [range_act, image_sub]
      exact ⟨τ.sub_mono fun i => ((C i).sub r l).1, τ.sub_mono fun i => ((C i).sub r l).2⟩
    | sup _ _ _ _ h k =>
      obtain ⟨_, x, h⟩ := h; obtain ⟨_, y, k⟩ := k
      exact ⟨_, x.sup y, fun a l => by simp only [Pi.sup_apply, Lin.Map.image_sup]; exact ⟨sup_le_sup (h a l).1 (k a l).1, sup_le_sup (h a l).2 (k a l).2⟩⟩
    | inf _ _ _ _ h k =>
      obtain ⟨_, x, h⟩ := h; obtain ⟨_, y, k⟩ := k
      exact ⟨_, x.inf y, fun a l => ⟨image_inf_le (h a l).1 (k a l).1, image_inf_le (h a l).2 (k a l).2⟩⟩
  refine ⟨_, w.preimage (fun a i => (C i).f a) fun e l m => funext fun i => ((C i).comm e l m).2.2.1, fun a l => ?_⟩
  have p : τ.ring (fun i => (C i).c a) * lim τ C a = act τ V fun i => (C i).f a := (map_mul ..).symm.trans (congrArg _ (funext fun i => ((C i).factor l).1))
  have q : τ.ring (fun i => (C i).g a) * act τ V (fun i => (C i).f a) = lim τ C a :=
    (map_mul τ.ring ..).symm.trans (congrArg _ (funext fun i => ((C i).factor l).2))
  ext y; simp only [Lin.Map.mem_preimage]
  exact ⟨fun m => (h a l).1 (Lin.Map.mem_image.2 ⟨_, m, congr($q y)⟩), fun m => (h a l).2 (Lin.Map.mem_image.2 ⟨_, m, congr($p y)⟩)⟩

theorem lim_basis (l : a ≤ D) : (lim τ C a).image (top τ C a) = τ.sub (N · a) ∧ top τ C a ⊓ (lim τ C a).preimage ⊥ = ⊥ := by
  simp only [top, range_act, image_sub]
  refine ⟨congrArg _ (funext fun i => ((C i).basis l).1), ?_⟩
  have := congrArg τ.sub (funext fun i => ((C i).basis l).2)
  rwa [τ.sub_inf, τ.sub_preimage, τ.sub_bot] at this

theorem rk_preimage (l : a ≤ D) {W} (s : W ≤ τ.sub (N · a)) : rk (top τ C a ⊓ (lim τ C a).preimage W) = rk W := by
  rw [← (lim τ C a).rk_exact, Lin.Map.ker, inf_right_comm, (lim_basis τ C l).2, Lin.Map.image_inf_preimage, (lim_basis τ C l).1]; simp [s]

theorem defect_eq {d : ℕ → κ → ℕ} {q h} {s : Fin h → S} (mem : ∀ c, s c ∈ sec q) (step : ∀ m, d m + q = d (m + 1)) (low : ∀ {m}, m ≤ h → d m ≤ D)
    {X : Ω.Sub Unit} (off : On Uᶜ X) (A B W : ℕ → _) (k : ∀ m ≤ h, letI f (W) := top τ C (d m) ⊓ (lim τ C (d m)).preimage W
      A m = f (τ.sub (N · (d m)) ⊓ X) ∧ B m = f (τ.sub (N · (d m)) ⊓ X ⊓ W m)) :
    defect (fun m c => act τ V ((all C).op (d m) (d (m + 1)) (s c))) A B =
      defect (fun m c => τ.ring (O · (d m) (d (m + 1)) (s c))) (fun m => τ.sub (N · (d m)) ⊓ X) W := by
  have basis {m} (l : m ≤ h) := lim_basis τ C (low l)
  refine defect_preimage (lim τ C <| d ·) _ (fun m l => ⟨(basis l).2, inf_le_left.trans (basis l).1.ge, k m l⟩) fun m l c => ?_
  have comm (i) := (C i).comm (step m) (low l) (mem c)
  have p : lim τ C (d (m + 1)) * act τ V ((all C).op (d m) (d (m + 1)) (s c)) = τ.ring (O · (d m) (d (m + 1)) (s c)) * lim τ C (d m) :=
    (map_mul τ.ring ..).symm.trans ((congrArg _ (funext fun i => (comm i).2.1)).trans (map_mul ..))
  have into {y} := ((all C).graded (act τ V)).act_top (x := y) (step m) (low l) (mem c)
  refine ⟨image_inf_le ?_ (image_le_of_off (τ.on_map fun i => (comm i).1) off disjoint_compl_right), fun y k => ⟨into k, congr($p y)⟩⟩
  rw [← (basis l).1, ← (basis l.le).1, Lin.Map.image_le_iff, Lin.Map.image_le_iff]
  exact fun y k => Lin.Map.mem_preimage.2 (Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, into k, congr($p y)⟩))

omit [AdicField σ K] in
theorem exists_kills (pow : ∀ m, ϖ ^ m ∈ sec 0) (T : Torsion fun _ : ℕ => uniformiser K V) : ∃ M, ((all C).graded T.act).Kills 0 (ϖ ^ M) :=
  T.nilpotent.imp fun M z a l y _ => by
    rw [add_zero] at l ⊢
    have k (m) : (all C).op a a (ϖ ^ m) = (all C).op a a 1 * (all C).op a a ϖ ^ m := by
      induction m with
      | zero => simp
      | succ m k => rw [pow_succ, (all C).op_mul (add_zero a) (add_zero a) l (pow m) (pow_one ϖ ▸ pow 1), k, pow_succ, mul_assoc]
    obtain ⟨r, d⟩ : (fun _ => uniformiser K V) ∣ (all C).op a a ϖ := pi_dvd_iff.2 fun i => (C i).small l
    have c : Commute (fun _ => uniformiser K V) r := funext fun i => Subtype.ext ((Bop.on_power (K := K) ∅ 1).central (r i).1)
    change T.act _ y ∈ ⊥
    rw [k, d, c.mul_pow, map_mul, map_mul, map_pow, z]; simp

variable [Fintype κ]

include C in
theorem exists_torsion {j : SitedFieldEmbedding (FieldUltrapower 𝒰 K) k} {e : SitedFieldEmbedding k Ω} (adic : AdicOver 𝒰 j) (eq : τ.j = e.comp j) (count : V.Countable) (sub : U ⊆ V)
    (pow : ∀ m, ϖ ^ m ∈ sec 0) (net : ∀ j c, x j c ∈ sec (Pi.single j 1)) {X Y} (off : On Uᶜ X) (const : (fun _ => X) ∈ words τ Z U e) (ties : Y ∈ words τ Z U e)
    {η : ℝ} (pos : 0 < η) : letI M (a) := τ.sub (N · a) ⊓ X
    ∃ (E : Graded sec D) (A B : E.Sub) (l : B.obj ≤ A.obj), E.Regular x ∧ (∃ M, E.Kills 0 (ϖ ^ M)) ∧
      (∀ a ≤ D, |rk (A.obj a) - rk (B.obj a) - exc (M a) (Y a)| ≤ η) ∧ ∀ j a, letI d (m : ℕ) := a + m • Pi.single j 1; d (n j) ≤ D →
        letI t (m c) := τ.ring (O · (d m) (d (m + 1)) (x j c))
        A.graded.defect a (Pi.single j 1) (x j) ≤ defect t (M <| d ·) ⊥ + η ∧
          (A.quot B l).defect a (Pi.single j 1) (x j) ≤ defect t (M <| d ·) (Y <| d ·) + η := by
  obtain ⟨X', cx, ex⟩ := exists_coherent τ C const
  obtain ⟨Y', cy, ey⟩ := exists_coherent τ C ties
  obtain ⟨T, A, B, le, h⟩ := (all C).exists_torsion (e := e.toEmb) (φ := act τ V) (fun r => Eq.trans congr($eq.symm _) (τ.sub_graph _)) (adic count sub) cx cy x pos
  have source {a} (l : a ≤ D) : (top τ C ⊓ X') a = top τ C a ⊓ (lim τ C a).preimage (τ.sub (N · a) ⊓ X) := by
    rw [Pi.inf_apply, ex a l, Lin.Map.preimage_inf, ← inf_assoc, inf_eq_left.2 (Lin.Map.image_le_iff.1 (lim_basis τ C l).1.le)]
  have rel {a} (l : a ≤ D) : (top τ C ⊓ X' ⊓ Y') a = top τ C a ⊓ (lim τ C a).preimage (τ.sub (N · a) ⊓ X ⊓ Y a) := by
    rw [Pi.inf_apply, source l, ey a l, inf_assoc, ← Lin.Map.preimage_inf]
  have splits (j) := Presented.Splits.pi (fun i => (C i).splits j) (C 0).one_mem
  refine ⟨_, A, B, le, fun j => (splits j).exact _, exists_kills C pow T, fun a l => ?_, fun j a l => ?_⟩
  · rw [excess_eq_rank_sub_rank_inf₂, ← rk_preimage τ C l (inf_le_left (b := X)), ← rk_preimage τ C l (inf_le_of_left_le (b := Y a) inf_le_left), ← rel l, ← source l]
    exact (h a l).1
  have low {m} (k : m ≤ n j) : a + m • Pi.single j 1 ≤ D := le_trans (by dsimp only; gcongr) l
  have bound {X} := defect_eq τ C (d := fun m => a + m • Pi.single j 1) (X := X) (net j) (fun _ => by rw [succ_nsmul, add_assoc]) low
  replace h := (h a (le_self_add.trans l)).2 j
  rw [((all C).graded (act τ V)).koszul_eq_koszulMap] at h
  let d (X : (κ → ℕ) → Ω.Sub Unit) (m : ℕ) := X (a + m • Pi.single j 1)
  have p := bound off (d (top τ C ⊓ X')) ⊥ ⊥ fun m l => ⟨source (low l), by simp only [Pi.bot_apply, inf_bot_eq, (lim_basis τ C (low l)).2]⟩
  have q := bound off (d (top τ C ⊓ X')) (d (top τ C ⊓ X' ⊓ Y')) (d Y) fun m l => ⟨source (low l), rel (low l)⟩
  exact ⟨h.1.trans (add_le_add_left p.le _), h.2.trans (add_le_add_left q.le _)⟩

end Integral

end SteinbergRankThree.Picard
