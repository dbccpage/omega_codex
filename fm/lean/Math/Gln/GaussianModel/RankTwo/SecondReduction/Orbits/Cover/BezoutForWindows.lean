import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.BezoutInFibre

noncomputable section
namespace RankTwoForms.Points.Far.Chart
open GaussianFoundations Maass Lattices Planes Filter Topology Finset RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {α 𝔸 κ κ' : Type} [Finite κ] [Finite κ']
  {s : Set Angle} {ε M c : ℝ} {d : ℕ} {A : F.Pt → F.K.Sub Unit} {g : G} {P : F.Chart} {Γ : F.K.Res.Sub κ}

theorem Stable.mem_window (h : P.Stable Γ) (l : Jordan s) {a : ℝ} (z : 0 ≤ a) (k : Nat.card κ' ≤ Nat.card κ) {f} (p : IsPoly F.Integral f)
    (c : Comaximal F.Integral (F.modulus 0 (F.arc 0 s) (Nat.card κ)) f) {y}
    (m : P.toU κ (P.high.res.smul f (P.high.res.smul (F.modulus 0 (F.arc 0 s) a) (P.toZ κ' y))) ∈ Γ ⊔ P.arc 0 s (Nat.card κ) κ) :
    y ∈ P.arc 0 s (Nat.card κ') κ' ⊔ P.low.res.window κ' Γ (a + 1) (Nat.card κ') := by
  have n : (0 : ℝ) ≤ Nat.card κ := by positivity
  have x : P.high.res.Closed (Γ.group.comap (P.toU κ)) := fun _ p _ => h.run_mem (.mul p)
  have closed := x.sup (P.closed_zeros (zero_mem _) l n)
  obtain ⟨u, i, v, j, e⟩ := Lin.Sub.mem_sup.1 m
  have m := closed.mem_of_smul (y := P.high.res.smul (F.modulus 0 (F.arc 0 s) a) (P.toZ κ' y)) c (isMonic_arc (zero_mem _) l n).poly p (AddSubgroup.mem_sup_right ⟨_, rfl⟩)
    (AddSubgroup.mem_sup.2 ⟨_, by simpa [← e] using i, _, (P.mem_arc (zero_mem _) l n).1 j, sub_add_cancel ..⟩)
  obtain ⟨B, b, e⟩ := (P.over_zero.divides (s := s)).exists_smul P.toPolys (equation_mem (zero_mem _) (F.density_arc 0 l)) z one_pos
  rw [show (P.u - fun i => Polynomial.C ((0 : F.I → Qbar) i)) = P.u by ext1; simp] at e
  obtain ⟨u, i, v, j, r⟩ := AddSubgroup.mem_sup.1 (closed b m)
  replace r := r.trans ((Acts.smul_comm _ b (isMonic_arc (zero_mem _) l z).poly _).trans (e _).symm)
  obtain ⟨E, q, idem⟩ := P.exists_idempotent (zero_mem _) l l.compl disjoint_compl_right n
  refine Lin.Sub.mem_sup.2 ⟨_, (P.toU_mem_arc l (by positivity) le_rfl).2 (P.zeros_le (zero_mem _) l l subset_rfl (by positivity) (mod_cast k) (idem (P.toZ κ' y)).1),
    P.toU κ' (P.high.res.smul E (P.toZ κ' y)), ?_, by simp⟩
  rw [P.toU_mem_window (by positivity) (by positivity) le_rfl, Acts.smul_comm _ (isPoly_pow P.u_mem _) q, ← r, map_add, map_add,
    (P.toU_eq_zero (y := P.high.res.smul E v)).2 (P.zeros_eq n ▸ s.union_compl_self ▸ (P.mem_zeros_iff (zero_mem _) l l.compl disjoint_compl_right n).2 ⟨P.closed_zeros (zero_mem _) l n q j, (idem v).2⟩), add_zero]
  exact le_sup_left (a := Γ) (x q i)

theorem Collision.mem_window {x : Row α P.low} {w D A} (h : P.Collision w D A x) {a : ℕ → ℝ} (z : 0 ≤ a) {v n r : ℕ} (l : v ≤ n) (f : mass D + 1 ≤ n) (i : r ∈ range d) {y y'}
    (e : P.toZ (Fin n) y' = P.high.res.smul (fun i => ∏ r ∈ range d, F.modulus 0 (F.arc 0 (tile d r)) (a r) i) (P.toZ (Fin v) y))
    (m : y' ∈ ValuedField.red (x.relations _ A D) ⊔ P.arc 0 (tile d r) n _) : y ∈ P.arc 0 (tile d r) v _ ⊔ x.window _ A D (a r + 1) v := by
  have q r := (isMonic_arc (zero_mem F.integralSequences) (@jordan_tile d r) (z r)).poly
  have u := Planes.IsPoly.prod (s := (range d).erase r) fun r _ => q r
  rw [← Nat.card_fin n] at f
  have := (h.stable_red f).mem_window (y := y) (@jordan_tile d r) (z r) (by simpa) u
    (.prod (fun r _ => q r) fun s j => comaximal_steps (zero_mem _) (ne_of_mem_erase j).symm (by positivity) (z s))
  rw [Acts.smul_smul _ u (q r), funext fun j => prod_erase_mul _ (fun r : ℕ => F.modulus 0 (F.arc 0 (tile d r)) (a r) j) i, ← e, toU_toZ, Nat.card_fin, Nat.card_fin] at this
  rw [Row.window_eq (κ := Fin n) _ h.nonneg (by linarith) h.on (add_nonneg (z r) zero_le_one) v.cast_nonneg (by simp)]; exact this m

theorem ArcOrbitConfiguration.windows (off : ∀ z, On P.low.sitesᶜ (A z)) (p : P.ArcOrbitConfiguration α 𝔸 ε M d A g) {a : ℕ → ℝ} (z : 0 ≤ a) (l : ∀ r, a r ≤ M) {v : ℕ}
    (h : P.Bound ε M (v + ∑ r ∈ range d, a r / d) c d A g) :
    exc ⊤ ((range d).inf fun r => (P.arc 0 (tile d r) v (Fin v) ⊔ (p.x r).window _ (onLeaf A g (p.w r) (node d r)) (p.D r) (a r + 1) v) ⊓
      P.outer _ p.order d A g p.o p.S p.turn r) + ∑ r ∈ range d, (p.x r).count (onLeaf A g (p.w r) (node d r)) (p.D r) (a r) / d ≤ c := by
  have q r := isMonic_arc (zero_mem F.integralSequences) (@jordan_tile d r) (z r)
  have f := IsMonic.prod (s := range d) fun r _ => q r
  simp only [sum_tiles] at f
  have o := IsOper.mul f.poly
  have o' := P.isOper_Ψ.comp (o.comp P.isOper_Φ)
  obtain ⟨n, fit, k⟩ := ((o'.fits (Q := F.high) (κ := Fin v)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (M + 1) (v + ∑ r ∈ range d, a r / d)))).exists
  rw [max_le_iff] at k
  have l r : a r ≤ n := by linarith [l r, k.1]
  obtain ⟨T, e, deg⟩ : ∃ T : F.K.Res.Map (Fin v) (Fin n), (∀ y, P.toZ _ (T y) = P.high.res.smul (fun i => ∏ r ∈ range d, F.modulus 0 (F.arc 0 (tile d r)) (a r) i) (P.toZ _ y)) ∧
      ∀ y, T y ∈ P.high.res.polys _ (v + ∑ r ∈ range d, a r / d) := by
    have r := F.high.ratio_len v.cast_nonneg
    refine ⟨_, fun y => ?_, fun y => Acts.oper_mem_polys _ o' (by simp [Acts.polys_eq_top]) r (F.high.ratio_add r f.ratio) (.of_forall fun i p d =>
      (P.degree_Ψ ..).trans_lt (Acts.degree_mul_lt_add le_rfl ((P.degree_Φ ..).trans_lt d)))⟩
    rw [toZ, AddMonoidHom.comp_apply, Acts.emb_oper _ o' fit, ← Acts.run_run _ P.isOper_Ψ (o.comp P.isOper_Φ), run_Φ_Ψ, ← Acts.run_run _ o P.isOper_Φ]; rfl
  have key {X Y Z : F.K.Res.Sub (Fin n)} {U} (a : Z ≤ Y) (b : ∀ y, T y ∈ X ⊓ Y) (c : T.preimage Z ≤ U) : exc ⊤ U + exc X Y ≤ exc X Z := by
    grw [excess_mono₃ (show ⊤ ≤ T.preimage (X ⊓ Y) from fun y _ => Lin.Map.mem_preimage.2 (b y)) c, T.excess_preimage_le₄]
    simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right a]; linarith
  grw [p.sum_div_le_excess_polys z k.1 l (by simp) k.2]
  refine le_trans (key (inf_mono_fun fun r _ => inf_le_left.trans (sup_le_sup_left (fun y m => ?_) _))
    (fun y => Lin.Sub.mem_inf.2 ⟨deg y, Lin.Sub.mem_finsetInf.2 fun r i => SetLike.le_def.1 le_sup_right ?_⟩)
    (Finset.le_inf fun r i => le_inf (fun y m => ?_) (Finset.le_inf fun b j y m => ?_))) (h p n k.1)
  · exact (P.mem_arc (zero_mem _) jordan_tile (z r)).2 (P.zeros_le (zero_mem _) jordan_tile jordan_tile subset_rfl (z r) (l r) ((P.mem_arc (zero_mem _) jordan_tile n.cast_nonneg).1 m))
  · exact (P.mem_arc (zero_mem _) jordan_tile (z r)).2 (Acts.ideal_le_of_dvd _ (q r) f.poly (.of_forall fun _ => dvd_prod_of_mem _ i) ⟨_, (e y).symm⟩)
  · have m := (Lin.Sub.mem_inf.1 (Lin.Sub.mem_finsetInf.1 (Lin.Map.mem_preimage.1 m) r i)).1
    exact (p.collision r).mem_window z (mod_cast (le_add_of_nonneg_right f.nonneg).trans k.2) (by linarith [p.le r, k.1]) i (e y) m
  have m := Lin.Sub.mem_finsetInf.1 (Lin.Sub.mem_inf.1 (Lin.Sub.mem_finsetInf.1 (Lin.Map.mem_preimage.1 m) r i)).2 b j
  have s θ : P.high.res.Stable (ValuedField.red (onLeaf A g p.o θ b)) := P.high.stable_res (Galois.Point.on _ (P.sites_high ▸ off _))
  have s := Class.inf _ (s (node d r)) (s (node d r + p.turn))
  have u := p.order_mem.1
  rw [P.mem_arc_sup (p.int b) jordan_tile u s] at m ⊢
  exact ((P.closed_zeros (p.int b) jordan_tile u).sup (Acts.closed_coeffsIn _ s)).mem_of_smul
    (.prod (fun r _ => (q r).poly) fun r _ => (p.apart b j).comaximal (p.int b) (zero_mem _) jordan_tile jordan_tile u (z r))
    (isMonic_arc (p.int b) (@jordan_tile d r) u).poly f.poly (AddSubgroup.mem_sup_left ⟨_, rfl⟩) (e y ▸ m)

end RankTwoForms.Points.Far.Chart
