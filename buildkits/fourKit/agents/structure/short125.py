def bonus(n,goal,gain):
    if goal<6*n-24:return 0
    stop=max(4,7*n-28-goal)
    return max(0,gain-stop)
