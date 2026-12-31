import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Koszul

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.NefGradedModule
open CategoryTheory Function RegularModule
open scoped Finset
universe u
variable {M : Weights} {R : Type u} [Ring R] {P Q N : NefGradedModule M R} {a b μ : M.nef} {n : ℕ} {s : Fin n → M.S} {u : P ⟶ Q} {v : Q ⟶ N}

theorem koszul_koszul (h : ∀ i, s i ∈ M.sec μ) (x) : P.koszul a μ s (P.koszul a μ s x) = 0 := Fits.kos_kos (fits h a) x

theorem Hom.koszul_comm (u : P ⟶ Q) (h : ∀ i, s i ∈ M.sec μ) (x I) : u.app _ (P.koszul a μ s x I) = Q.koszul a μ s (fun I => u.app _ (x I)) I :=
  congr($(Fits.comm (fits h a) u) x I)

variable [Length R]

theorem regular_iff_half (f : ∀ a, P.length a ≠ ⊤) : P.Regular ↔ ∀ (a μ : M.nef) {n} (s : Fin n → M.S), M.IsNet μ s →
    2 * rlen (LinearMap.range (P.koszul a μ s)) = ∑ I : Finset (Fin n), P.hilbert (a + I.card • μ) :=
  forall₅_congr fun a _ _ _ h => Fits.exact_iff (fits (M.net_mem h) a) f

def IsTower (w : Finset (Fin n) → M.nef) (s : Fin n → M.S) : Prop := ∃ a μ : M.nef, M.IsNet μ s ∧ w = fun I => a + #I • μ

theorem IsTower.fits {w} (h : IsTower w s) : Fits w s := by obtain ⟨a, μ, h, rfl⟩ := h; exact RegularModule.fits (M.net_mem h) a

theorem regular_iff_tower : P.Regular ↔ ∀ {n w} {s : Fin n → M.S}, IsTower w s → LinearMap.ker (kos P w s) ⊑ LinearMap.range (kos P w s) :=
  ⟨by rintro p n _ s ⟨a, μ, h, rfl⟩; exact p a μ s h, fun p a μ _ _ h => p ⟨a, μ, h, rfl⟩⟩

alias ⟨Regular.tower, Regular.of_tower⟩ := regular_iff_tower

theorem Regular.shift (h : P.Regular) (c) : (P.shift c).Regular :=
  fun a μ _ _ k => h.tower (w := fun I => c + (a + #I • μ)) ⟨c + a, μ, k, by simp [add_assoc]⟩

theorem Regular.of_retract (h : Q.Regular) (u : P ⟶ Q) (v : Q ⟶ P) (e : u ≫ v = 𝟙 P) : P.Regular := .of_tower fun {n w s} k => by
  refine (((h.tower k).map (onPi w v)).right ((map_swap (Fits.comm k.fits v)).trans_le LinearMap.map_le_range)).left fun x m => ⟨onPi w u x, ?_, ?_⟩
  · simpa [LinearMap.mem_ker.1 m] using congr($(Fits.comm k.fits u) x).symm
  · exact funext fun I => congr(Hom.app $e _ (x I))

namespace IsShortExact
variable (h : IsShortExact u v)
include h

theorem left_iff {w} (k : Fits w s) : LinearMap.ker (kos P w s) ⊑ LinearMap.range (kos P w s) ↔
    LinearMap.range (onPi w u) ⊓ LinearMap.ker (kos Q w s) ⊑ (LinearMap.range (onPi w u)).map (kos Q w s) := by
  have i : LinearMap.ker (onPi w u) ⊑ ⊥ := by simpa [ker_onPi] using Almost.pi fun I => almost_bot.2 (h.injective (w I))
  rw [← acyclic_ker (k.comm u), ← acyclic_bot]
  exact ⟨(·.congr (almost_of_le bot_le) i), (·.congr i (almost_of_le bot_le))⟩

theorem right_iff {w} (k : Fits w s) :
    LinearMap.ker (kos N w s) ⊑ LinearMap.range (kos N w s) ↔ Acyclic (kos Q w s) (LinearMap.range (onPi w u)) := by
  have i : LinearMap.ker (onPi w v) ⊑ LinearMap.range (onPi w u) := by rw [ker_onPi, range_onPi]; exact .pi fun I => h.exact _
  have j : LinearMap.range (onPi w u) ⊑ LinearMap.ker (onPi w v) := almost_of_le fun _ ⟨x, e⟩ => e ▸ funext fun I => h.comp ..
  rw [← acyclic_bot, ← acyclic_comap (k.comm v) (by simpa [range_onPi] using Almost.pi fun I => h.surjective (w I))]
  exact ⟨(·.congr i j), (·.congr j i)⟩

theorem regular_left (q : Q.Regular) (r : N.Regular) : P.Regular :=
  .of_tower fun k => (h.left_iff k.fits).2 (exact_left (Fits.range_le k.fits) (q.tower k) ((h.right_iff k.fits).1 (r.tower k)))

theorem regular_middle (p : P.Regular) (r : N.Regular) : Q.Regular :=
  .of_tower fun k => exact_middle (Fits.range_le k.fits) ((h.left_iff k.fits).1 (p.tower k)) ((h.right_iff k.fits).1 (r.tower k))

theorem regular_right (p : P.Regular) (q : Q.Regular) : N.Regular :=
  .of_tower fun k => (h.right_iff k.fits).2 (exact_right (Fits.range_le k.fits) ((h.left_iff k.fits).1 (p.tower k)) (q.tower k))

end IsShortExact

theorem Regular.prod (h : P.Regular) (k : Q.Regular) : (P.prod Q).Regular :=
  (IsShortExact.of (u := P.inl Q) (v := P.snd Q) (fun _ => LinearMap.inl_injective) (fun _ => .inl_snd) fun _ => Prod.snd_surjective).regular_middle h k

theorem Regular.coker (p : P.Regular) (q : Q.Regular) (u : P ⟶ Q) (i : ∀ a, len (LinearMap.ker (u.app a)) = 0) : u.range.quot.Regular :=
  IsShortExact.regular_right (u := u) (v := u.range.mkQ) ⟨fun _ x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩, i,
    fun _ => lenMod_of_le (Submodule.ker_mkQ _).le, fun _ => lenMod_of_le (Submodule.range_mkQ _).ge⟩ p q

theorem Regular.injective (p : P.Regular) (h : M.IsNet (b - a) s) : len (⨅ i, LinearMap.ker (P.act a b (s i))) = 0 := by
  obtain ⟨w, k, rfl, e⟩ : ∃ w, IsTower w s ∧ w ∅ = a ∧ ∀ i, w {i} = b :=
    ⟨_, ⟨a, ⟨_, M.net_nef h⟩, h, rfl⟩, by simp, fun i => Subtype.ext (by simp)⟩
  refine almost_bot.1 ((((p.tower k).comap (.single R _ ∅)).left fun x m => funext fun I => ?_).right fun x ⟨y, e⟩ => ?_)
  · have z (i J c) (o : J = ∅ → c = b) : P.act (w J) c (s i) (Pi.single (M := fun I => P.obj (w I)) ∅ x J) = 0 := by
      obtain rfl | j := eq_or_ne J ∅
      · obtain rfl := o rfl; exact (Submodule.mem_iInf _).1 m i
      · simp [j]
    exact (kos_apply ..).trans (Finset.sum_eq_zero fun i m => smul_eq_zero_of_right _ (z _ _ _ fun o => by rw [← Finset.insert_erase m, o]; exact e i))
  · simpa [kos_apply] using (congr_fun e ∅).symm

theorem Regular.surjective (p : P.Regular) {μ} (h : M.IsNet μ s) (e : b - a = μ) (l : b - n • μ ∈ M.nef) :
    lenMod ⊤ (⨆ i, LinearMap.range (P.act a b (s i))) = 0 := by
  obtain ⟨w, k, rfl, t⟩ : ∃ w, IsTower w s ∧ w .univ = b ∧ ∀ i, w (.erase .univ i) = a := by
    refine ⟨_, ⟨⟨_, l⟩, ⟨_, M.net_nef h⟩, h, rfl⟩, Subtype.ext (by simp), fun i => Subtype.ext ?_⟩
    obtain _ | n := n
    · exact i.elim0
    · simp [succ_nsmul]; grind
  refine (((p.tower k).comap (.single R _ .univ)).left fun x _ => funext fun I => ?_).right fun x ⟨y, o⟩ => ?_
  · exact (kos_apply ..).trans (Finset.sum_eq_zero fun i m => by simp [show I.erase i ≠ .univ from fun o => I.notMem_erase i (by simp [o])])
  · rw [← show kos P w s y .univ = x by simp [o], kos_apply]
    exact sum_mem fun i _ => zsmul_mem (Submodule.mem_iSup_of_mem i (by rw [← t i]; exact ⟨_, rfl⟩)) _

theorem Regular.length_le (p : P.Regular) (b) : ∃ C : ℕ, ∀ a, P.length a ≤ C * P.length (b + a) := by
  suffices ∀ μ ∈ M.nef, ∃ (m : μ ∈ M.nef) (C : ℕ), ∀ a, P.length a ≤ C * P.length (⟨μ, m⟩ + a) from (this _ b.2).2
  refine fun μ m => AddSubmonoid.closure_induction ?_ ⟨zero_mem _, 1, fun a => by simp [← AddSubmonoid.zero_def]⟩ ?_ (M.nef_le m)
  · refine fun μ ⟨n, s, h⟩ => ⟨M.net_nef h, n, fun a => ?_⟩
    rw [length, ← len_ker_add_range (.pi fun i => P.act a (⟨μ, M.net_nef h⟩ + a) (s i)), LinearMap.ker_pi, p.injective (by simpa), zero_add]
    exact (len_mono le_top).trans (by simp [len_pi, length])
  · refine fun μ ν _ _ ⟨m, C, h⟩ ⟨m', D, k⟩ => ⟨add_mem m m', D * C, fun a => (k a).trans ?_⟩
    rw [Nat.cast_mul, mul_assoc, ← AddSubmonoid.mk_add_mk _ _ _ m m', add_assoc]; gcongr; exact h _

theorem Good.of_surjective (q : Q.Good) (v : Q ⟶ N) (s : ∀ a, Surjective (v.app a)) (r : N.Regular) : N.Good := by
  have l (a) : N.length a ≤ Q.length a := by simpa [LinearMap.range_eq_top.2 (s a), length] using len_map_le (v.app a) ⊤
  refine ⟨r, fun a => ne_top_of_le_ne_top (q.finite a) (l a), q.torsion.imp fun n h a b e => LinearMap.ext <| (s a).forall.2 fun x => ?_,
    fun c a μ m => (q.grows c a μ m).imp fun C h => h.mono fun k => (l _).trans⟩
  simp [← v.comm (e ▸ M.one_mem_wt (nsmul_nonneg M.unit_nonneg n)), h a b e]

theorem Good.of_retract (h : Q.Good) (u : P ⟶ Q) (v : Q ⟶ P) (e : u ≫ v = 𝟙 P) : P.Good :=
  h.of_surjective v (fun a x => ⟨u.app a x, congr(Hom.app $e a x)⟩) (h.regular.of_retract u v e)

theorem Good.shift (h : P.Good) (c) : (P.shift c).Good :=
  ⟨h.regular.shift c, fun _ => h.finite _, h.torsion.imp fun _ k _ _ e => k _ _ (by simpa using e), fun k a μ m =>
    (h.grows k (c + a) μ m).imp fun _ h => h.mono fun _ l => by rwa [add_assoc] at l⟩

theorem Good.of_subsingleton (h : ∀ a, Subsingleton (P.obj a)) : P.Good :=
  have e (a) : P.length a = 0 := by rw [length, Subsingleton.elim ⊤ (⊥ : Submodule R _), len_bot]
  ⟨fun _ _ _ _ _ => lenMod_of_le (Subsingleton.elim ..).le, by simp [e], ⟨0, fun _ _ _ => Subsingleton.elim ..⟩, fun _ _ _ _ => ⟨0, .of_forall (by simp [e])⟩⟩

end SteinbergRankThree.Bundles.Curves.NefGradedModule
