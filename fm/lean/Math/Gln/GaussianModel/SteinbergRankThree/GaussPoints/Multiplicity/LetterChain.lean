import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LatticeProductWords
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PermutationInvariance

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset RankTwoForms RankTwoForms.ValuedField

variable {F E : Lin} [Tensor F] [Tensor E] [ValuedField E] {k : SubField F} {B : Fibre k} (j : SitedFieldEmbedding B.κ E) (θ : ℝ) (N A : F.Sub Unit)
  (I K : B.κ.Sub Unit) (T : Set Site) (η c : ℝ)

def Steps (X : LatticeSystem F E) : Prop := ∀ N' A' M, On Tᶜ N' → On Tᶜ A' → Lies Tᶜ M → latticeSystemMk N' A' M = X →
  ∃ R, k R ∧ R ≤ N' ⊓ N ∧ exc R (A' ⊔ A) ≤ η * (exc N' A' * exc N A) ∧
    len (M * cutLat θ (j (B.c N)) (j K)) (M * cutLat θ (j (B.c N)) (j I) ⊔ sub (j (B.c R))) ≤ c * (exc N' A' * exc N A)

variable {j θ N A I K T η c} {N' A' R : F.Sub Unit} {M : E.Mod Unit} {Λ : ℝ}

theorem cutLat_le (p : 0 ≤ θ) (l : K ≤ B.c N) : cutLat θ (j (B.c N)) (j K) ≤ lat (j (B.c N)) := sup_le (by gcongr) (by grw [← p]; simp)

variable (p : 0 ≤ θ) (kn : k N) (n : On T N) (a : On T A) (i : On T I) (o : On T K) (ik : I ≤ K) (le : K ≤ B.c N)
include p kn n i o ik le

theorem mul_cutLat_le {g : Equiv.Perm Site} (m : Lies (g '' T)ᶜ M) :
    M * move g (cutLat θ (j (B.c N)) (j I)) ≤ M * move g (cutLat θ (j (B.c N)) (j K)) ∧
      twist θ (M * move g (cutLat θ (j (B.c N)) (j K))) ≤ M * move g (cutLat θ (j (B.c N)) (j I)) := by
  have := lies_cutLat (θ := θ) (j.on (B.c.on kn n)) (j.on i); have := lies_cutLat (θ := θ) (j.on (B.c.on kn n)) (j.on o)
  rw [← mul_twist, ← move_twist]
  exact ⟨mul_le_mul_of_apart le_rfl ((move g).mono (by unfold cutLat; gcongr)),
    mul_le_mul_of_apart le_rfl ((move g).mono (by grw [cutLat_le p le]; exact le_sup_right))⟩

include a

theorem Steps.len_le (h : Steps j θ N A I K T η c (latticeSystemMk N' A' M)) {g : Equiv.Perm Site} (n' : On (g '' T)ᶜ N') (a' : On (g '' T)ᶜ A')
    (m : Lies (g '' T)ᶜ M) (b : M ≤ ball 0) (r : IsMinimiser k Λ (N' ⊓ perm g N) (A' ⊔ perm g A) R) :
    len (M * move g (cutLat θ (j (B.c N)) (j K))) (M * move g (cutLat θ (j (B.c N)) (j I)) ⊔ sub (j (B.c R))) ≤
      (c + θ * Λ * η) * exc (N' ⊓ perm g N) (A' ⊔ perm g A) := by
  have e : ⇑g⁻¹ '' (g '' T)ᶜ = Tᶜ := by simp [← Equiv.image_compl]
  obtain ⟨R', m', l, s, h⟩ := h _ _ _ (e ▸ On.image n' g⁻¹) (e ▸ On.image a' g⁻¹) (e ▸ Lies.image m g⁻¹) (latticeSystemMk_perm _)
  have ⟨u, v⟩ := mul_cutLat_le (j := j) p kn n i o ik le m
  have e := congrArg Sys.rank (sys_mul n' a' (N' := perm g N) (A' := perm g A) (by sites) (by sites))
  rw [← (perm g).excess_hom_eq] at s; rw [← len_move g] at h
  simp only [Sys.rank_mul, Sys.rank_sys, Emb.excess_hom_eq, Hom.map_sup, perm_perm_inv, move_mul_eq, move_move_inv, move_sub, ← j.map_perm,
    ← B.c.map_perm g m'] at e s h
  have := r.nonneg; have := lies_cutLat (θ := θ) (j.on (B.c.on kn n)) (j.on o)
  grw [len_sup_sub_le p u v ((mul_le_inf b (by grw [cutLat_le p le]; simp)).trans (inf_le_of_left_le b)) (j (B.c (perm g R'))), h, j.excess_hom_eq,
    excess_c_le_excess (k.perm_mem _ m') r.mem, r.exc_le_mul_exc_sup (k.perm_mem _ m') (by simpa using (perm g).mono l), ← le_sup_left (b := R), s, e]
  linarith

theorem Steps.words_le (t : ∀ {ι : Type} [Finite ι] (X Y : B.κ.Sub ι), red (j (X ⊔ Y)) = red (j X) ⊔ red (j Y)) {P : Sys F} (l : Layout P T)
    (pos : 0 < θ) (kp : k l.N) {m q r r' : ℕ} (c0 : 0 ≤ c + θ * Λ * η) (mq : 2 * q ≤ m) (rq : (0 : ℝ) ≤ r' - r - 2 * q)
    (h : ∀ a b, a + b = m - (2 * q + 1) → Steps j θ N A I K T η c
      (.plain (B.c.push j) P * (latticeSystemMk N A (cutLat θ (j (B.c N)) (j I)) ^ (q + a) * latticeSystemMk N A (cutLat θ (j (B.c N)) (j K)) ^ (q + b))))
    (min : IsMinimiser k Λ (l.source m N) (l.kernel m A) R) :
    θ * (r' - r - 2 * q) * exc (l.words m B N K r') (l.words m B N I r ⊔ B.c R) ≤ m * ((c + θ * Λ * η) * exc (l.source m N) (l.kernel m A)) := by
  have := l.on_A; have cp := l.copies; have lN := l.on_N; have n' := B.c.on kn n; have P' := B.c.on kp lN; have := j.on P'
  obtain ⟨L, eL⟩ : ∃ L : ℕ → ℕ → E.Mod Unit, ∀ i a, L i a = if a < i then cutLat θ (j (B.c N)) (j I) else cutLat θ (j (B.c N)) (j K) := ⟨_, fun _ _ => rfl⟩
  have oL (i' a) : Lies T (L i' a) := by rw [eL]; split_ifs <;> exact lies_cutLat (j.on n') (j.on ‹_›)
  let Γ (s : Finset ℕ) (i) := lat (j (B.c l.N)) * ∏ a ∈ s, move (l.g a) (L i a)
  have off {b s} (m : b ∉ s) (i) : Lies (l.g b '' T)ᶜ (Γ s i) :=
    Lies.mul (by sites) (Lies.finsetProd fun a _ => Lies.compl (Lies.image (oL ..) _) (cp.pairwise (by grind)))
  have cls (s : Finset ℕ) (i) : latticeSystemMk (l.N ⊓ s.inf fun a => perm (l.g a) N) (l.A ⊔ s.sup fun a => perm (l.g a) A) (Γ s i) =
      .plain (B.c.push j) P * ∏ a ∈ s, latticeSystemMk N A (L i a) := by
    induction s using Finset.induction with
    | empty => simpa [Γ, l.sys_eq] using (LatticeSystem.plain_sys (A := l.A) (B.c.push j) kp).symm
    | insert b s m ih =>
      rw [prod_insert m, mul_left_comm, ← ih, ← latticeSystemMk_perm (N := N) (l.g b), latticeSystemMk_mul (On.image n _) (On.image a _) (Lies.image (oL ..) _)]
      · simp [Γ, m, inf_left_comm, sup_left_comm, mul_left_comm]
      exacts [by sites, by sites, off m _]
  have split {i} (lt : i < m) : Γ (range m) i = Γ ((range m).erase i) i * move (l.g i) (cutLat θ (j (B.c N)) (j K)) ∧
      Γ (range m) (i + 1) = Γ ((range m).erase i) i * move (l.g i) (cutLat θ (j (B.c N)) (j I)) := by
    simp only [Γ, ← prod_erase_mul _ _ (mem_range.2 lt), mul_assoc]
    constructor <;> congr! 3 <;> grind
  have near (i e : ℕ) (lt : i + e ≤ m) : twist (θ * e) (Γ (range m) i) ≤ Γ (range m) (i + e) := by
    induction e with
    | zero => simp
    | succ e ih =>
      grw [← add_assoc, (split (i := i + e) lt).2, ← (mul_cutLat_le p kn n ‹On T I› o ik le (off (notMem_erase _ _) _)).2, ← (split (i := i + e) lt).1, ← ih (by omega)]
      simp [mul_add, add_comm]
  have w (i e) (lt : i + e ≤ m) : Γ (range m) i ≲ Γ (range m) (i + e) := ⟨_, near i e lt⟩
  have sum (e) (lt : 2 * q + e ≤ m) :
      len (Γ (range m) q) (Γ (range m) (q + e) ⊔ sub (j (B.c R))) ≤ e * ((c + θ * Λ * η) * exc (l.source m N) (l.kernel m A)) := by
    induction e with
    | zero => simp [len_of_le]
    | succ e ih =>
      have in' : q + e < m := by omega
      have := w q e in'.le; have := w (q + e) 1 in'
      have no := notMem_erase (q + e) (range m)
      have key := h e (m - (2 * q + 1) - e) (by omega)
      rw [← card_range (q + e), show q + (m - _ - e) = #(Ioo (q + e) m) by simp; omega] at key
      have e₁ := cls ((range m).erase (q + e)) (q + e)
      simp only [eL, prod_apply_ite, prod_const] at e₁
      replace key := Steps.len_le (η := η) (c := c) (j := j) (Λ := Λ) (R := R) p kn n a i o ik le (by rw [e₁]; convert key <;> grind) (by sites) (by sites) (off no _)
        (by simpa using mul_le_ball (lat_le_ball (j (B.c l.N))) (finsetProd_le_ball (F := (range m).erase (q + e)) (I := fun a => move (l.g a) (L (q + e) a))
          fun a _ => by rw [eL]; split_ifs <;> grw [cutLat_le p (by order)] <;> simp))
      rw [inf_assoc, sup_assoc, inf_comm _ (perm _ N), sup_comm _ (perm _ A), ← inf_insert (f := fun a => perm (l.g a) N),
        ← sup_insert (f := fun a => perm (l.g a) A), insert_erase (mem_range.2 in'), ← (split in').1, ← (split in').2] at key
      grw [← add_assoc, len_triangle _ (Γ (range m) (q + e) ⊔ sub (j (B.c R))) _, ih (by omega), len_sup_of_le le_sup_right, key min]
      simp [add_mul, Layout.source, Layout.kernel]
  obtain ⟨e, me⟩ := exists_add_of_le mq
  have := w q e (by omega)
  let J := (Galois.Point.comp red j.toPoint).toSitedFieldEmbedding fun _ _ X Y => show _ ≤ rk (red (j X) ⊔ red (j Y)) by rw [← t, red.rk_eq, j.rk_eq]
  calc _ = (θ * (m - r - q) - θ * (m - r' + q)) * exc (J (l.words m B N K r')) (J (atLeast (range m) (fun i => perm (l.g i) I) r ⊔ B.c R)) := by
        rw [J.excess_hom_eq, Layout.words, Layout.words, inf_sup_assoc_of_le _ (B.c.mono min.mem min.source min.le), Hulls.excess_inf_right_of_le₂ inf_le_left]; ring
    _ ≤ _ * exc (lead (θ * (m - r' + q)) (Γ (range m) q)) (lead (θ * (m - r - q)) (Γ (range m) (q + e) ⊔ sub (j (B.c R)))) := by
        refine mul_le_mul_of_nonneg_left (excess_mono₃ ?_ ?_) (by nlinarith only [p, rq]) <;> change _ ≤ _
        · rw [Layout.words, l.c_source kp kn n]
          refine (le_lead_prod_cutLat j cp P' n' o p t le _ _).trans (le_trans ?_ (lead_mono le_rfl (zero_add q ▸ near 0 q (by omega))))
          simp [Γ, eL, mul_add]
        have h := (near (q + e) q (by omega)).trans (le_of_eq_of_le (by unfold Γ; congr! 3; grind) (prod_cutLat_le j cp P' n' i p (range m) r))
        rw [mul_sub, ← lead_twist]
        refine (lead_le_of_le_sup_ball (s := θ * (m - r + 1)) ?_ (by linarith only [pos])).trans (lead_sub ..).le
        grw [Hom.map_sup, h]; simp [sup_right_comm]
    _ ≤ _ := (mul_excess_lead_le _ _ (by nlinarith only [p, rq])).trans ((sum e me.ge).trans (mul_le_mul_of_nonneg_right (by gcongr; omega) (mul_nonneg c0 (exc_nonneg ..))))

end SteinbergRankThree.Gauss.Fibre
