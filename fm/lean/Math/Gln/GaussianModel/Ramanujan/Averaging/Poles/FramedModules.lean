import Gln.GaussianModel.Ramanujan.Averaging.Poles.Frames
import Gln.GaussianModel.Ramanujan.Averaging.Poles.CoordinateGraph
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Periodicity

namespace RamanujanBound.Variety

open Filter

variable {k : Type} [CommRing k] {X : Variety k} {N : X.Mod} {h : X.G} {σ : X.A} {m l D C : ℕ} {ε : ℝ}

theorem Mod.SmallPoles.pow (S : N.SmallPoles h σ m ε D C) (ne : l ≠ 0) : N.SmallPoles h (σ ^ l) (l * m) ε D C where
  poles b j le := pow_mul σ l j ▸ S.poles b _ (le.trans_eq (by push_cast; ring))
  higher i b x hx := by rw [pow_right_comm, ← pow_sub_one_mul ne, mul_smul, S.higher i b x hx, smul_zero]

theorem Mod.SmallPoles.nsmul (S : N.SmallPoles h σ (m * l) ε (D * l) C) (ne : l ≠ 0) : N.SmallPoles (l • h) σ m ε D C where
  poles b j le := by
    rw [smul_smul, smul_smul]
    have : (1 : ℝ) ≤ l := mod_cast ne.bot_lt
    exact S.poles _ j (by push_cast; nlinarith [C.cast_nonneg (α := ℝ)])
  higher i b := by rw [smul_smul, smul_smul]; exact S.higher i _

theorem exists_poleBound [IsNoetherianRing X.A] {T : Set X.Point} {S : X.Mod → Prop} (ne : l ≠ 0)
    (H : ∀ w : T, ∃ m > 0, ∃ σ ∈ X.deg (m • h), σ ∉ w.1.ideal ∧ ∀ᶠ C in atTop, ∀ N, S N → N.SmallPoles h σ m ε (D * l) C) :
    ∃ b : X.PoleBound T (l • h), ∀ N, S N → b.Holds ε N := by
  choose m pos σ mem n H using H
  obtain ⟨s, av⟩ := Avoids.exists_finset (T := T) (s := fun w => ⟨_, _, mem w⟩) fun w m => ⟨_, n ⟨w, m⟩⟩
  obtain ⟨C, H⟩ := (s.eventually_all.2 fun w _ => H w).exists
  have p := s.prod_pos fun w _ => pos w
  choose r e using fun w : s => exists_eq_mul_left_of_dvd ((Finset.dvd_prod_of_mem m w.2).mul_right l)
  refine ⟨⟨_, _, D, C, (fun w : s => σ w ^ r w) ∘ s.equivFin.symm, p, fun i => ?_, fun w hw => ?_⟩, fun N hN i => .nsmul ?_ ne⟩
  · rw [smul_smul, e (s.equivFin.symm i), mul_smul]; exact X.pow_mem (mem _) _
  · obtain ⟨i, ni⟩ := av w hw
    exact ⟨s.equivFin i, by simpa using mt (w.isPrime.mem_of_pow_mem _) ni⟩
  · dsimp only
    rw [e (s.equivFin.symm i)]
    exact (H _ (s.equivFin.symm i).2 N hN).pow (left_ne_zero_of_mul (e _ ▸ mul_ne_zero p.ne' ne))

end RamanujanBound.Variety

namespace RamanujanBound.Average.Poles

open Variety Filter Function Stage

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra K F] {P : Variety k} {B : P.Params} {R : Roots B} {n : ℕ} {I : Ideal P.A}
  {G : Graph (horizontal B I) n} {N : (R.stage n).Mod} {M : P.Mod}

theorem irr_toProd : (P.prod (space k (Fin n))).irr.map (R.toProd n).ring ≤ (R.stage n).irr.radical := by
  have a : (R.toProd n).ring.comp (P.fst _).ring = (R.Q.fst _).ring.comp R.π.ring := RingHom.ext R.toProd_fst
  have b : (R.toProd n).ring.comp (P.snd _).ring = (R.Q.snd _).ring := RingHom.ext (Algebra.TensorProduct.productMap_right_apply _ _)
  have c (X : Variety k) : (X.prod (space k (Fin n))).irr = X.irr.map (X.fst _).ring * (space k _).irr.map (X.snd _).ring := rfl
  rw [c, c, Ideal.map_mul, Ideal.map_map, Ideal.map_map, a, b, Ideal.radical_mul, ← Ideal.map_map]
  exact Ideal.mul_le_inf.trans (inf_le_inf ((Ideal.map_mono R.affine.out).trans (Ideal.map_radical_le _)) Ideal.le_radical)

theorem sameSpan (H : R.Lies G N) : SameSpan (R.toProd n) N := by
  intro d g x hx span S hS
  let r : (R.stage n).G →+ (P.prod (space k (Fin n))).G := R.retract.prodMap (.id _)
  have re g : r ((R.toProd n).deg g) = g := Prod.ext ((congrArg R.retract (add_zero _)).trans (R.retract_deg _)) (zero_add _)
  let A := AddSubgroup.closure {x : N | ∃ a b, ∃ y ∈ N.deg b, r b = d ∧ (R.toProd n).ring a • y = x}
  let V : Subring (R.stage n).A :=
    { carrier := {q | ∀ x ∈ A, q • x ∈ A}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' a b x m := by rw [add_smul]; exact add_mem (a x m) (b x m)
      neg_mem' a x m := by simpa using a x m
      mul_mem' a b x m := by rw [mul_smul]; exact a _ (b x m) }
  have gen {q} (h : ∀ b, ∀ y ∈ N.deg b, r b = d → ∃ a b, ∃ z ∈ N.deg b, r b = d ∧ (R.toProd n).ring a • z = q • y) : q ∈ V :=
    (AddSubgroup.closure_le (A.comap (DistribSMul.toAddMonoidHom N q))).2 fun _ ⟨a, b, y, hy, e, c⟩ =>
      let ⟨a', b', z, hz, e', c'⟩ := h b y hy e
      AddSubgroup.subset_closure ⟨a * a', b', z, hz, e', by rw [map_mul, mul_smul, c', smul_comm, c]; rfl⟩
  have base a : (R.toProd n).ring a ∈ V := gen fun b y hy e => ⟨a, b, y, hy, e, rfl⟩
  have all : ∀ q, q ∈ V := mem_of_coord (fun a => (Subring.closure_le (t := V.comap (R.Q.fst _).ring)).2 (by
    rintro _ (⟨a, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact (congrArg (· ∈ V) (R.toProd_fst a)).mp (base _)
    refine gen fun b y hy e => ?_
    obtain ⟨z, hz⟩ := (bijective_smul H.saturated ((R.toBase n).form ⟨_, _, R.first_mem i⟩) fun w m o =>
      (R.first_notMem i m.2 (((R.toBase n).mem_pt (R.first_mem i)).2 o)).elim).2 ((R.lines n i).val j • y)
    refine ⟨(P.fst _).ring (R.first i), _, _, N.proj_mem ((R.lines n i).deg + b - (R.toBase n).deg (R.retract (R.L i).deg)) z, ?_, ?_⟩
    · rw [map_sub, map_add, e, sub_eq_iff_eq_add', add_left_inj]
      exact Prod.ext (R.retract_deg _).symm rfl
    · rw [R.toProd_fst, ← N.proj_smul ((R.toBase n).map_mem (R.first_mem i))]
      exact (congrArg _ hz).trans (N.proj_of_mem (N.smul_mem ((R.lines n i).mem j) hy))) (R.generate.ge trivial))
    fun j => R.toProd_coord j ▸ base _
  have m : x ∈ A := Submodule.span_induction (fun y ⟨_, e, m⟩ => AddSubgroup.subset_closure ⟨1, _, y, m, e ▸ re d, by rw [map_one, one_smul]⟩)
    (zero_mem _) (fun _ _ _ _ => add_mem) (fun q y _ => all q y) span
  suffices ∀ c : ℤ, c • N.proj ((R.toProd n).deg g) x ∈ S by simpa only [one_smul, N.proj_of_mem hx] using this 1
  refine AddSubgroup.closure_induction ?_ (by simp) (fun _ _ _ _ a b c => by rw [map_add, smul_add]; exact add_mem (a c) (b c))
    (fun _ _ a c => by simpa only [map_neg, smul_neg, neg_smul] using a (-c)) m
  rintro _ ⟨a, b, y, hy, rfl, rfl⟩ c
  induction a using (P.prod (space k (Fin n))).O.induction with
  | add _ _ a b => rw [map_add, add_smul, map_add, smul_add]; exact add_mem a b
  | mem l a ha =>
    rw [N.proj_eq_ite (N.smul_mem ((R.toProd n).map_mem ha) hy)]
    split_ifs with e
    · rw [← eq_sub_iff_add_eq', ← map_sub] at e
      subst e
      rw [re] at hS
      exact smul_comm c ((R.toProd n).ring a) y ▸ hS a (by rwa [sub_sub_cancel]) _ (zsmul_mem hy c)
    · simp

variable [P.Integral] {r : M →ₛₗ[(R.toBase n).ring] N}

theorem exists_collapse (H : R.Lies G N) (bij : ∀ g, Set.BijOn r (M.deg g) (N.deg ((R.toBase n).deg g))) :
    ∃ κ : N →+ M, (∀ b, Set.BijOn κ (N.deg b) (M.deg (R.δ G b))) ∧ (∀ a y, κ ((R.toBase n).ring a • y) = a • κ y) ∧
      ∀ j y, G.den.val • κ ((coord R.Q j).val • y) = G.num j • κ y := by
  obtain ⟨κ, hκ⟩ : ∃ κ : N →+ M, ∀ {b y}, y ∈ N.deg b → κ y ∈ M.deg (R.δ G b) ∧ r (κ y) = H.period b y := by
    choose u mem e using fun b (y : N.deg b) => (bij _).surjOn (H.period_mem'.2 y.2)
    exact ⟨N.addOfParts fun b => .mk' (u b) fun x y => (bij _).injOn (mem ..) (add_mem (mem ..) (mem ..)) (by simp only [map_add, e, Submodule.coe_add]),
      fun hy => by rw [Mod.addOfParts_apply _ hy]; exact ⟨mem .., e ..⟩⟩
  refine ⟨κ, fun b => ⟨fun _ m => (hκ m).1, fun x hx y hy e => (H.period b).injective (by rw [← (hκ hx).2, e, (hκ hy).2]), fun m hm => ?_⟩, fun a y => ?_, fun j y => ?_⟩
  · obtain ⟨y, e⟩ := (H.period b).surjective (r m)
    have hy := H.period_mem'.1 (e ▸ (bij _).1 hm)
    exact ⟨y, hy, (bij _).injOn (hκ hy).1 hm ((hκ hy).2.trans e)⟩
  · induction y using N.induction with
    | add _ _ a b => simp only [smul_add, map_add, a, b]
    | mem b y hy =>
    induction a using P.O.induction with
    | add _ _ a b => simp only [add_smul, map_add, a, b]
    | mem g a ha =>
      have h := hκ (N.smul_mem ((R.toBase n).map_mem ha) hy)
      rw [map_add, R.δ_deg, H.period_add] at h
      exact (bij _).injOn h.1 (M.smul_mem ha (hκ hy).1) (by rw [h.2, map_smul, map_smulₛₗ, (hκ hy).2])
  · induction y using N.induction with
    | add _ _ a b => simp only [smul_add, map_add, a, b]
    | mem b y hy =>
      have h := hκ (N.smul_mem (coord R.Q j).mem hy)
      rw [map_add, show R.δ G (coord R.Q j).deg = G.deg from (R.δ_mk G 0 1).trans (by simp)] at h
      refine (bij _).injOn (M.smul_mem G.den.mem h.1) (M.smul_mem' (G.num_mem j) (hκ hy).1) ?_
      rw [r.map_smulₛₗ, r.map_smulₛₗ, h.2, (hκ hy).2]
      exact H.period_coord b j y

variable {Φ : Functions K F (horizontal B I)}

theorem exists_embedding (H : R.Lies G N) (bij : ∀ g, Set.BijOn r (M.deg g) (N.deg ((R.toBase n).deg g))) {x : Fin n → F}
    (hx : ∀ j, Φ.ρ (G.num j) = Φ.ρ G.den.val * x j) {ι : Type} {c : ι → P.Form} {d : ι → P.G} (av : P.Avoids (horizontal B I) c)
    (framed : ∀ i, Φ.Framed M (d i) (c i)) :
    ∃ E : Embedding K ((M →ₛₗ[Φ.ρ] F) → F) (ev Φ.ρ x) (R.toProd n) N, ∀ b, E.e '' N.deg b = (fun m α => α m) '' M.deg (R.δ G b) := by
  obtain ⟨κ, hκ, base, co⟩ := exists_collapse H bij
  let e : N →+ (M →ₛₗ[Φ.ρ] F) → F := .mk' (fun y α => α (κ y)) fun _ _ => by ext; simp
  have smul a y : e ((R.toBase n).ring a • y) = Φ.ρ a • e y := funext fun α => (congrArg α (base a y)).trans (α.map_smulₛₗ ..)
  let V : Subring (P.prod (space k (Fin n))).A :=
    { carrier := {a | ∀ y, e ((R.toProd n).ring a • y) = ev Φ.ρ x a • e y}
      zero_mem' _ := by simp only [map_zero, zero_smul]
      one_mem' _ := by simp only [map_one, one_smul]
      add_mem' a b y := by simp only [map_add, add_smul, a y, b y]
      neg_mem' a y := by simp only [map_neg, neg_smul, a y]
      mul_mem' a b y := by simp only [map_mul, mul_smul, a _, b y] }
  refine ⟨⟨e, mem_of_coord (V := V) (fun a y => by rw [R.toProd_fst, ev_fst, smul]) fun j y => ?_, fun b y hy z hz eq => ?_, fun a g y hy => ?_⟩,
    fun b => by rw [← (hκ b).image_eq, Set.image_image]; rfl⟩
  · rw [R.toProd_coord, ev_coord]
    refine funext fun α => mul_left_cancel₀ ((Φ.ker G.den.mem).not.2 G.den_ne) ?_
    simpa only [α.map_smulₛₗ, hx, smul_eq_mul, mul_assoc] using! congr(α $(co j y))
  · refine (hκ b).injOn hy hz ((bij _).injOn ((hκ b).1 hy) ((hκ b).1 hz) (H.saturated.eq fun w hw => ?_))
    obtain ⟨i, ni⟩ := av _ hw
    obtain ⟨_, α, _, -, h, -⟩ := framed i
    have := (h _ _ (sub_mem ((hκ b).1 hy) ((hκ b).1 hz))).2 fun i => (map_sub ..).trans (sub_eq_zero.2 (congrFun eq (α i)))
    rw [smul_sub, sub_eq_zero] at this
    exact ⟨(R.toBase n).form (c i), ((R.toBase n).mem_pt (c i).mem).not.1 ni, by simpa only [r.map_smulₛₗ] using! congr(r $this)⟩
  · have := Φ.mem_sec.1 ((Φ.sec 0).smul_mem a (Φ.mem P.one_mem))
    simpa only [map_zero, zero_add, map_one, Algebra.algebraMap_eq_smul_one] using this.exists_smul Φ.nonempty Φ.ker H.saturated hy e smul

variable (R Φ) in
theorem Functions.exists_poleBound (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [P.Projective] [Infinite K] [FinTrdeg K F]
    (reg : ∀ z ∈ horizontal B I, IsRegularLocalRing z.Ring) :
    ∃ n H, (R.stage n).Polarises H ∧ ∀ ε > 0, ∃ G : Graph (horizontal B I) n, ∀ l ≠ 0, ∀ {ι : Type} (c : ι → P.Form) (d : ι → P.G),
      P.Avoids (horizontal B I) c → ∃ b : (R.stage n).PoleBound ((R.toBase n).pt ⁻¹' horizontal B I) (l • H), ∀ N : (R.stage n).Mod,
        R.Lies G N ∧ (∃ (M : P.Mod) (r : M →ₛₗ[(R.toBase n).ring] N), (∀ g, Set.BijOn r (M.deg g) (N.deg ((R.toBase n).deg g))) ∧
          ∀ i, Φ.Framed M (d i) (c i)) → b.Holds ε N := by
  obtain ⟨n, h, hh, tame⟩ := Φ.exists_tame p reg
  have eq : (R.toProd n).deg (bidegree₂ n h 1) = (R.π.deg h, (1 : ℤ)) := by
    rw [show bidegree₂ n h 1 = (h, (1 : ℤ)) from Prod.ext (show h + 1 • 0 = h by simp) rfl]; exact Prod.ext (add_zero _) rfl
  refine ⟨n, (R.toProd n).deg (bidegree₂ n h 1), eq ▸ (R.polarises hh).prod (ordinary_space k _).polarises, fun ε pos => ?_⟩
  obtain ⟨L, x, G, hG, hx, tame⟩ := tame ε pos
  have δ (b : ℕ) : R.δ G (b • (R.toProd n).deg (bidegree₂ n h 1)) = b • (h + L • h) := by rw [map_nsmul, eq, R.δ_mk, R.retract_deg, one_smul, hG]
  refine ⟨G, fun l ne ι c d av => ?_⟩
  obtain ⟨s, hs⟩ := av.exists_finset
  obtain ⟨D, gen⟩ := (s.eventually_all.2 fun i _ => ((hh.ample.nsmul L.succ_ne_zero).nsmul ne).eventually_generated (-d i)).exists
  refine Variety.exists_poleBound (D := D) ne fun ⟨w, hw⟩ => ?_
  have pt : (P.fst _).pt ((R.toProd n).pt w) = (R.toBase n).pt w := by
    have (s : P.Form) : s.val ∈ ((P.fst _).pt ((R.toProd n).pt w)).ideal ↔ s.val ∈ ((R.toBase n).pt w).ideal := by
      rw [Map.mem_pt _ s.mem, Map.mem_pt _ s.mem, Map.mem_pt _ ((P.fst _).map_mem s.mem), R.toProd_fst]
    exact le_antisymm (le_of_forms fun s => (this s).1) (le_of_forms fun s => (this s).2)
  obtain ⟨i, ni⟩ := hs _ hw
  obtain ⟨t, ht, nt⟩ := gen i i.2 ((R.toBase n).pt w)
  obtain ⟨u, nu, hu⟩ : ∃ u : P.Form, u.val ∉ ((R.toBase n).pt w).ideal ∧ ∀ {M}, Φ.Framed M (d i) (c i) → Φ.Framed M ((D * l) • (h + L • h)) u :=
    ⟨_, (Point.isPrime _).mul_notMem ni nt, fun {M} f => f.summand ⟨_, t, ht⟩ (a := 0) (u := .id) (v := .lsmul _ _ t) (fun _ _ _ => by simpa)
      (fun _ _ m => M.smul_mem' ht m (by rw [sub_zero, add_comm])) (fun _ => rfl) (by simp only [Nat.succ_eq_add_one]; module)⟩
  obtain ⟨m, pm, σ, hσ, nσ, C₀, bound⟩ := tame ((R.toProd n).pt w) (pt ▸ hw) (D * l) u (pt ▸ nu)
  refine ⟨m, pm, _, map_nsmul (R.toProd n).deg .. ▸ (R.toProd n).map_mem hσ, ((R.toProd n).mem_pt hσ).not.1 nσ, ?_⟩
  have pol : (P.prod (space k (Fin n))).Polarises (bidegree₂ n h 1) := by
    rw [show bidegree₂ n h 1 = (h, (1 : ℤ)) from Prod.ext (show h + 1 • 0 = h by simp) rfl]; exact hh.prod (ordinary_space k _).polarises
  refine (exists_smallPoles (K := K) (ρ := ev Φ.ρ x) (fun a => (ev_fst _ _ (algebraMap k _ a)).trans (Φ.commutes a)) pol (irr_toProd (R := R)) pm hσ ε
    (D * l) C₀).mono fun C small N ⟨H, M, r, bij, framed⟩ => ?_
  obtain ⟨E, im⟩ := exists_embedding H bij hx av framed
  obtain ⟨κ, α, v, hv, mem, sum⟩ := hu (framed i)
  choose v' hv' e using fun j => (im ((D * l) • (R.toProd n).deg (bidegree₂ n h 1))).ge ⟨v j, (δ _).symm ▸ hv j, rfl⟩
  refine small E (fun j => (Φ.ρ u.val)⁻¹ • .proj (α j)) v' (sameSpan H) hv' (fun y => ?_) fun b j le y hy q => bound b j le _ ?_
  · induction y using N.induction with
    | add _ _ a b => exact (a.and b).mono fun t c => by simp only [map_add, add_smul, Finset.sum_add_distrib, c]
    | mem b y hy =>
      obtain ⟨z, -, c⟩ := (im b).le ⟨y, hy, rfl⟩
      exact (sum z).mono fun t ht => funext fun β => by simp [← c, e, mul_assoc, ← Finset.mul_sum, ht, Φ.ne_zero nu]
  · obtain ⟨z, hz, c⟩ := (im _).le ⟨y, hy, rfl⟩
    exact c ▸ (mul_inv_cancel_left₀ (Φ.ne_zero nu) (α q z)).symm ▸ (mem _ z (δ b ▸ hz)).1 q

end RamanujanBound.Average.Poles
